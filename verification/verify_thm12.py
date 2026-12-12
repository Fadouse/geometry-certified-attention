#!/usr/bin/env python3
"""CPU stress tests of Theorems 11–12 and the product-lattice corollary.

The script checks random and structured instances, counts counterexamples and
exits with status 1 if there is any. Run: python verify_thm12.py [--quick]
Only numpy and scipy are needed; the full run takes a few minutes on one core.
"""
import heapq
import json
import math
import pathlib
import sys
import time

import numpy as np
from scipy.special import beta as beta_fn
from scipy.special import betainc

RNG = np.random.default_rng(20261211)
STAT, FAIL = {}, []
REL = 1e-9          # relative slack for floating-point comparisons


def check(name, ok, info=""):
    c = STAT.setdefault(name, [0, 0])
    c[0] += 1
    if not ok:
        c[1] += 1
        if len(FAIL) < 40:
            FAIL.append((name, str(info)))


def leq(a, b):
    return a <= b * (1 + REL) + 1e-12


# ----------------------------------------------------------------- scalars
def phi(x):
    """(e^x - 1 - x)/x^2, increasing on the real line."""
    return 0.5 + x / 6 + x * x / 24 if abs(x) < 1e-4 else (math.expm1(x) - x) / (x * x)


def xi(x):
    return math.expm1(min(x, 700.0)) - x


def expm1s(x):
    return math.expm1(min(x, 700.0))


def sinhs(x):
    return math.sinh(min(x, 700.0))


def bennett(a, s2):
    """B(a): log moment generating function of the mean-zero two-point law on {a, -s2/a}."""
    return float(np.logaddexp(math.log(a * a / (a * a + s2)) - s2 / a,
                              math.log(s2 / (a * a + s2)) + a))


def bracket(s2, theta, m):
    """Theorem 4 with the symmetric envelope [-theta, theta]: returns kappa-, kappa+, u_c."""
    if m <= 1 or s2 <= 1e-300 or theta <= 0:
        return 0.0, 0.0, 0.0
    uc = min(theta, math.sqrt((m - 1) * s2))
    s2 = min(s2, uc * uc)
    return max(bennett(-uc, s2), 0.0), bennett(uc, s2), uc


def cap(nu, h):
    """F_nu(h): share of the uniform law within height fraction h of the pole (nu=d-1 sphere, d+1 ball)."""
    h = min(max(h, 0.0), 2.0)
    return 0.5 * betainc(nu / 2, 0.5, h * (2 - h)) if h <= 1 else 1 - 0.5 * betainc(nu / 2, 0.5, h * (2 - h))


# --------------------------------------------------------------- hierarchy
class Tree:
    """Cycling midpoint bisection of [-R, R]^d to depth L; node (l, c) is a contiguous row range."""

    def __init__(self, K, V, R, L):
        n, d = K.shape
        lo, hi, code = np.full((n, d), -R), np.full((n, d), R), np.zeros(n, np.int64)
        for l in range(L):
            ax = l % d
            mid = 0.5 * (lo[:, ax] + hi[:, ax])
            bit = K[:, ax] >= mid
            lo[bit, ax], hi[~bit, ax] = mid[bit], mid[~bit]
            code = 2 * code + bit
        o = np.argsort(code, kind="stable")
        self.K, self.V, self.code = K[o], V[o], code[o]
        self.n, self.d, self.R, self.L = n, d, R, L
        self.lo = [np.searchsorted(self.code >> (L - l), np.arange(2 ** l), "left") for l in range(L + 1)]
        self.hi = [np.searchsorted(self.code >> (L - l), np.arange(2 ** l), "right") for l in range(L + 1)]
        self.cache = {}

    def delta(self, l):
        """Diameter bound of a depth-l cell: c0 R 2^{-l/d} with c0 = 4 sqrt(d)."""
        return 4 * math.sqrt(self.d) * self.R * 2 ** (-l / self.d)

    def cell_diam(self, l):
        a, r = divmod(l, self.d)
        return 2 * self.R * 2.0 ** (-a) * math.sqrt(r / 4 + self.d - r)

    def node(self, l, c):
        key = (l, c)
        if key not in self.cache:
            a, b = int(self.lo[l][c]), int(self.hi[l][c])
            if b == a:
                self.cache[key] = None
            else:
                Kc, Vc = self.K[a:b], self.V[a:b]
                kb, vb = Kc.mean(0), Vc.mean(0)
                Kt, Vt = Kc - kb, Vc - vb
                m = b - a
                self.cache[key] = dict(
                    l=l, c=c, m=m, a=a, b=b, kb=kb, vb=vb, rho=float(np.sqrt((Kt ** 2).sum(1).max())),
                    Sig=Kt.T @ Kt / m, Svk=Vt.T @ Kt / m,
                    sV=float(np.linalg.norm(Vt, 2) / math.sqrt(m)) if m > 1 else 0.0)
        return self.cache[key]

    def level(self, l):
        return [nd for nd in (self.node(l, c) for c in range(2 ** l)) if nd is not None]


def evaluate(nd, q, order, Upar=math.inf):
    """Bracket and closure of one node from its summary (Theorem 4 and Theorem 11(i))."""
    m, sbar = nd["m"], float(q @ nd["kb"])
    th = float(np.linalg.norm(q)) * nd["rho"]
    s2 = max(float(q @ nd["Sig"] @ q), 0.0)
    km, kp, uc = bracket(s2, th, m)
    if uc == 0.0:
        chi = 0.0
    else:
        chi = min(math.sqrt(max(expm1s(bennett(2 * uc, 4 * min(s2, uc * uc)) - 2 * km), 0.0)),
                  sinhs(uc), math.sqrt(m - 1))
    e0 = nd["sV"] * chi
    if order == 0:
        mu, e = nd["vb"], e0
    else:
        g = nd["Svk"] @ q
        mu = nd["vb"] + 0.5 * (math.exp(-km) + math.exp(-kp)) * g
        e = 0.5 * (math.exp(-km) - math.exp(-kp)) * float(np.linalg.norm(g)) \
            + nd["sV"] * math.exp(-km) * 0.5 * max(xi(-uc), xi(uc))
    U = min(sbar + th, Upar)
    return dict(nd=nd, lzm=math.log(m) + sbar + km, lzp=math.log(m) + min(sbar + kp, U), mu=mu, e=e, e0=e0,
                vb=nd["vb"], th=th, sig=math.sqrt(s2), w=kp - km, U=U, exact=False)


def open_leaf(tree, nd, q):
    s = tree.K[nd["a"]:nd["b"]] @ q
    sm = float(s.max())
    w = np.exp(s - sm)
    lz = sm + math.log(float(w.sum()))
    mu = (w @ tree.V[nd["a"]:nd["b"]]) / w.sum()
    return dict(nd=nd, lzm=lz, lzp=lz, mu=mu, e=0.0, e0=0.0, vb=mu, th=0.0, sig=0.0, w=0.0, U=sm, exact=True)


def certificate(items, mode, MV):
    """Theorem 11: returns (O_hat, eta per node).  mode is 'close' (minimax weights) or 'prune'."""
    lzm = np.array([it["lzm"] for it in items])
    lzp = np.array([it["lzp"] for it in items])
    ex = np.array([it["exact"] for it in items])
    sh = lzm.max()
    zm, zp = np.exp(lzm - sh), np.exp(np.minimum(lzp - sh, 700.0))
    A = zm.sum() - zm
    if mode == "close":
        wgt = np.where(ex, zm, (2 * zp * zm + A * (zp + zm)) / (zp + zm + 2 * A))
    else:
        wgt = np.where(ex, zm, 0.0)
    if wgt.sum() <= 0:
        return None, np.full(len(items), math.inf)
    MU = np.array([it["mu"] for it in items])
    O = (wgt[:, None] * MU).sum(0) / wgt.sum()
    pip = zp / (A + zp)
    if mode == "close":
        eta = (zp - zm) / (zp + zm + 2 * A) * np.linalg.norm(MU - O, axis=1) + pip * np.array([it["e"] for it in items])
    else:
        VB = np.array([it["vb"] for it in items])
        eta = pip * np.minimum(np.linalg.norm(VB - O, axis=1) + np.array([it["e0"] for it in items]),
                               np.linalg.norm(O) + MV)
    return O, np.where(ex, 0.0, eta)


def dense(tree, q):
    s = tree.K @ q
    p = np.exp(s - s.max())
    p /= p.sum()
    return p @ tree.V, s, p


def run_alg2(tree, q, eps, order, rule, mode, MV):
    """Algorithm 2 with refinement rule 'level', 'best' (largest envelope top U) or 'greedy' (largest eta)."""
    items, evals, rows, opened, tick = [evaluate(tree.node(0, 0), q, order)], 1, 0, [], 0
    while True:
        O, eta = certificate(items, mode, MV)
        if eta.sum() <= eps:
            return dict(O=O, cert=float(eta.sum()), items=items, eta=eta, evals=evals, rows=rows, opened=opened)
        cand = [i for i, it in enumerate(items) if not it["exact"]]
        if rule == "level":
            i = min(cand, key=lambda j: (items[j]["nd"]["l"], items[j]["nd"]["c"]))
        elif rule == "best":
            i = max(cand, key=lambda j: items[j]["U"])
        else:
            i = max(cand, key=lambda j: eta[j])
        it = items.pop(i)
        nd = it["nd"]
        if nd["l"] == tree.L:
            items.append(open_leaf(tree, nd, q))
            rows += nd["m"]
            opened.append(it)
        else:
            for c in (2 * nd["c"], 2 * nd["c"] + 1):
                ch = tree.node(nd["l"] + 1, c)
                evals += 1
                if ch is not None:
                    items.append(evaluate(ch, q, order, it["U"]))
        tick += 1


# ------------------------------------------------------------------- tests
def lipschitz_values(K, L1, dv=3):
    """v(k) = L1/sqrt(dv) * sin(W k + phase), rows of W of unit norm: Lipschitz constant at most L1."""
    W = RNG.standard_normal((dv, K.shape[1]))
    W /= np.linalg.norm(W, axis=1, keepdims=True)
    return L1 / math.sqrt(dv) * np.sin(K @ W.T + RNG.uniform(0, 6.28, dv))


def diam(V):
    return max(float(np.sqrt(((V[i:i + 512, None, :] - V[None, :, :]) ** 2).sum(-1).max())) for i in range(0, len(V), 512))


def test_scalars(trials):
    for _ in range(trials):
        th = float(np.exp(RNG.uniform(-6, 2)))
        m = int(RNG.integers(2, 40))
        x = RNG.uniform(-1, 1, m) ** int(RNG.integers(1, 4))
        x -= x.mean()
        x *= th * RNG.uniform(0.2, 1.0) / np.abs(x).max()          # centred scores inside [-th, th]
        s2 = float((x ** 2).mean())
        km, kp, uc = bracket(s2, th, m)
        kap = math.log(np.exp(x).mean())
        chi = math.sqrt(max(m * (np.exp(2 * x) / np.exp(x).sum() ** 2).sum() - 1, 0))
        check("Theorem 4(ii): bracket contains kappa", leq(km, kap) and leq(kap, kp), (th, m))
        check("Theorem 4(i): Samuelson cap", np.abs(x).max() <= uc * (1 + REL))
        check("Theorem 4(iii): width <= s2(phi(u)-phi(-u)) <= 2(sinh th - th)",
              leq(kp - km, s2 * (phi(uc) - phi(-uc))) and leq(s2 * (phi(uc) - phi(-uc)), 2 * (math.sinh(th) - th)))
        check("Theorem 4(iii): kappa+ <= log(1+s2 phi(u)), kappa+ <= u_c", leq(kp, math.log1p(s2 * phi(uc))) and leq(kp, uc))
        check("Theorem 4(iii): kappa- >= log(1+s2 phi(-u)) >= 0", leq(math.log1p(s2 * phi(-uc)), km))
        cb = min(math.sqrt(max(math.expm1(bennett(2 * uc, 4 * s2) - 2 * km), 0)), math.sinh(uc), math.sqrt(m - 1))
        check("Theorem 11(i): chi <= e0/sigma_V <= sinh(theta)", leq(chi, cb) and leq(cb, math.sinh(th)))
        if th <= 1:
            w = 2 * (math.sinh(th) - th)
            check("Thm 12(a.i): constants for theta <= 1", w <= 0.3505 * th ** 3 and math.expm1(w) <= 0.42 * th ** 3
                  and math.sinh(th) <= 1.1753 * th and xi(th) <= 0.7183 * th ** 2)
        # symmetric laws and the mixing inequality used in part (b)(iii)
        y = np.concatenate([x, -x])
        chis = math.sqrt(max(np.exp(2 * y).mean() / np.exp(y).mean() ** 2 - 1, 0))
        sy = math.sqrt((y ** 2).mean())
        check("Thm 12(b.iv): symmetric node, chi^2 >= 1-(1+s^2/2)^-2, chi >= min(s,1)/sqrt2",
              leq(1 - (1 + sy * sy / 2) ** -2, chis ** 2) and leq(min(sy, 1) / math.sqrt(2), chis))


def test_hierarchy():
    for d in range(1, 65):
        t = Tree(np.zeros((1, d)), np.zeros((1, 1)), 1.0, 0)
        for l in range(0, 6 * d + 3):
            check("Lemma 5.2: cell diameter <= 4 sqrt(d) R 2^{-l/d}", leq(t.cell_diam(l), t.delta(l)))


def test_a(d, n, L, beta, kind, eps, R=1.0, L1=1.0, MV=1.0):
    """Theorem 12(a): uniform and mixed frontiers, the depth l*, level-order work."""
    K = RNG.uniform(-R, R, (n, d))
    if kind == "lip":
        V = lipschitz_values(K, L1)
    else:
        V = RNG.standard_normal((n, 3))
        V *= MV * RNG.uniform(0, 1, (n, 1)) ** 0.2 / np.linalg.norm(V, axis=1, keepdims=True)
    tree = Tree(K, V, R, L)
    DV = diam(tree.V)
    q = RNG.standard_normal(d)
    q *= beta / R / np.linalg.norm(q)
    O, _, _ = dense(tree, q)
    out = {}
    for order in (0, 1):
        for l in range(0, L):
            for mixed in (False, True):
                nodes = tree.level(l)
                if mixed:                                   # refine a random half one level further
                    pick = RNG.random(len(nodes)) < 0.5
                    nodes = [x for nd, p in zip(nodes, pick) for x in
                             ([nd] if not p else [c for c in (tree.node(l + 1, 2 * nd["c"]), tree.node(l + 1, 2 * nd["c"] + 1)) if c])]
                items = [evaluate(nd, q, order) for nd in nodes]
                Oh, eta = certificate(items, "close", MV)
                tot, th = float(eta.sum()), max(it["th"] for it in items)
                vs = max(it["nd"]["sV"] for it in items)
                check("Theorem 11(ii): error <= certificate", leq(float(np.linalg.norm(Oh - O)), tot))
                check("rho_C <= cell diameter", leq(max(it["nd"]["rho"] for it in items), tree.cell_diam(l)))
                cap_v = DV / 2 if kind != "lip" else min(DV / 2, L1 * tree.cell_diam(l) / 2)
                check("Thm 12(a.i): spectral spread <= half diameter", leq(vs, cap_v) and leq(vs, MV))
                if th <= 1:
                    core = 0.25 * DV * th ** 3 + (1.75 * vs * th if order == 0 else 1.2 * vs * th * th)
                    check("Thm 12(a.i) frontier bound (order %d)" % order, leq(tot, core), (d, l, beta, tot, core))
                    if order == 0:
                        alt = 0.25 * DV * th ** 3 + 3 * vs * max(it["sig"] for it in items)
                        check("Thm 12(a.i) frontier bound, spread form (order 0)", leq(tot, alt), (d, l, beta, tot, alt))
        # the explicit depth l*
        ar = (1.75, 1.2)[order]                              # a_0 = 7/4, a_1 = 6/5
        thp = (eps / (ar * DV)) ** (1 / (order + 1)) if kind == "bdd" else \
            (eps * beta / (ar * L1 * R)) ** (1 / (order + 2))
        ths = min(1.0, (2 * eps / DV) ** (1 / 3), thp)
        ls = max(0, math.ceil(d * math.log2(4 * math.sqrt(d) * beta / ths)))
        out[order] = ls
        if ls <= L:
            r = run_alg2(tree, q, eps, order, "level", "close", MV)
            depth = max(it["nd"]["l"] for it in r["items"])
            check("Thm 12(a.ii): level-order stops by depth l*", depth <= ls and len(r["items"]) <= 2 ** ls, (d, ls, depth))
            check("Thm 12(a.ii): work <= 2^{l*+1}-1, no row read", r["evals"] <= 2 ** (ls + 1) - 1 and r["rows"] == 0)
            check("Thm 12(a.ii): certified error <= eps", leq(float(np.linalg.norm(r["O"] - O)), eps))
            out[(order, "used")] = (depth, len(r["items"]), r["evals"])
    return out


def ball(n, d, R):
    X = RNG.standard_normal((n, d))
    return X * (R * RNG.uniform(0, 1, (n, 1)) ** (1 / d) / np.linalg.norm(X, axis=1, keepdims=True))


def test_b(d, n, b, beta, eps, MV=1.0, R=1.0):
    """Theorem 12(b)(i)-(ii): best-first pruning on the ball, arbitrary bounded values."""
    K = ball(n, d, R)
    V = RNG.standard_normal((n, 3))
    V *= MV / np.linalg.norm(V, axis=1, keepdims=True)
    L = max(1, math.ceil(math.log2(n / b)))
    while True:
        tree = Tree(K, V, R, L)
        if (tree.hi[L] - tree.lo[L]).max() <= b:
            break
        L += 1
    q = RNG.standard_normal(d)
    q *= beta / R / np.linalg.norm(q)
    O, s, p = dense(tree, q)
    smax, tau = float(s.max()), math.log(2 * n * MV / eps)
    r = run_alg2(tree, q, eps, 0, "best", "prune", MV)
    N = lambda t: int((s > smax - t).sum())
    thL = beta / R * tree.cell_diam(L)
    check("Thm 12(b.i): certified error <= eps", leq(float(np.linalg.norm(r["O"] - O)), eps) and r["cert"] <= eps)
    for it in r["opened"]:
        sl = s[it["nd"]["a"]:it["nd"]["b"]]
        check("Thm 12(b.i): opened leaf is active and lies in the shell",
              it["U"] > smax - tau and sl.min() > smax - tau - 2 * it["th"] - 1e-9)
    check("Thm 12(b.i): rows <= N(tau + 2 theta_L)", r["rows"] <= N(tau + 2 * thL), (r["rows"], N(tau + 2 * thL)))
    nb = 1 + 2 * sum(min(2 ** l, N(tau + 2 * beta / R * tree.cell_diam(l))) for l in range(L))
    check("Thm 12(b.i): node evaluations bound", r["evals"] <= nb, (r["evals"], nb))
    # cap regularity with the empirical constant, F = F_{d+1}
    nu = d + 1
    hs = np.sort(1 - s / beta)                                  # height fractions, closest to the pole first
    F = np.array([cap(nu, h) for h in hs])
    # The first cap condition starts at n F = 1, including all earlier arrivals.
    lam = max(1.0, n * F[0], float((np.arange(1, n + 1) / np.maximum(1.0, n * F)).max()))
    lo_, hi_ = 0.0, 2.0
    for _ in range(80):
        mid = 0.5 * (lo_ + hi_)
        lo_, hi_ = (mid, hi_) if n * cap(nu, mid) < lam else (lo_, mid)
    h1 = hi_
    check("Thm 12(b.ii): s_max >= beta(1-h1)", smax >= beta * (1 - h1) - 1e-9)
    h = h1 + (tau + 2 * thL) / beta
    check("Thm 12(b.ii): rows <= Lambda n F(h1 + (tau+2 theta_L)/beta)", leq(r["rows"], lam * n * cap(nu, h)))
    if h <= 1:
        cnu = 1 / (nu * beta_fn(nu / 2, 0.5))
        three = lam * 6 ** (nu / 2) / 6 * (lam / cnu + n * (tau / beta) ** (nu / 2) + n * (2 * thL / beta) ** (nu / 2))
        check("Thm 12(b.ii): three-term bound", leq(lam * n * cap(nu, h), three))
    return dict(rows=r["rows"], evals=r["evals"], bound=N(tau + 2 * thL), lam=lam, L=L, capbound=lam * n * cap(nu, h))


def test_cap(samples):
    for d in (2, 3, 5, 9, 17):
        for name, nu, X in (("sphere", d - 1, None), ("ball", d + 1, None)):
            G = RNG.standard_normal((samples, d))
            x1 = G[:, 0] / np.linalg.norm(G, axis=1)
            if name == "ball":
                x1 = x1 * RNG.uniform(0, 1, samples) ** (1 / d)
            for h in (0.02, 0.1, 0.3, 0.7, 1.0, 1.4):
                f, emp = cap(nu, h), float((x1 > 1 - h).mean())
                check("Lemma 5.3: cap law (Monte Carlo, 5 sigma)", abs(emp - f) <= 5 * math.sqrt(f * (1 - f) / samples) + 1e-9, (name, d, h, emp, f))
    for nu in range(1, 60):
        cnu = 1 / (nu * beta_fn(nu / 2, 0.5))
        for h in np.linspace(1e-4, 1, 60):
            x = h * (2 - h)
            check("Lemma 5.3: c_nu x^{nu/2} <= F_nu <= x^{nu/2}/2", leq(cnu * x ** (nu / 2), cap(nu, h)) and leq(cap(nu, h), 0.5 * x ** (nu / 2)))


def true_stats(tree, nd, s, p):
    sl = s[nd["a"]:nd["b"]]
    w = np.exp(sl - sl.max())
    pc = w / w.sum()
    return float(p[nd["a"]:nd["b"]].sum()), math.sqrt(max(nd["m"] * float((pc ** 2).sum()) - 1, 0.0)), pc


def test_lattice(d, g, a, beta, eps, axis, MV=1.0, R=1.0):
    """Theorem 12(b)(iii): necessity on lattice keys with adversarial values, every refinement rule."""
    ax = -R + (2 * np.arange(g) + 1) * R / g
    K = np.stack(np.meshgrid(*([ax] * d), indexing="ij"), -1).reshape(-1, d)
    n, b = g ** d, a ** d
    L = d * int(round(math.log2(g / a)))
    q = np.zeros(d)
    if axis:
        q[0] = 1.0
    else:
        q = RNG.standard_normal(d)
    q *= beta / R / np.linalg.norm(q)
    tree = Tree(K, np.zeros((n, 1)), R, L)
    s = tree.K @ q
    V = np.zeros((n, 2))
    for c in range(2 ** L):                                 # signs balanced in every leaf, + on its top half
        lo, hi = int(tree.lo[L][c]), int(tree.hi[L][c])
        check("Thm 12(b.iv) lattice: leaves hold exactly b rows", hi - lo == b)
        o = np.argsort(s[lo:hi], kind="stable")
        V[lo + o[b // 2:], 0], V[lo + o[:b // 2], 0] = MV, -MV
    tree.V, tree.cache = V, {}
    O, s, p = dense(tree, q)
    delta_l = 2 * R / g
    sigL = float(np.linalg.norm(q)) * delta_l * math.sqrt((a * a - 1) / 12)
    chi0 = math.inf
    for nd in tree.level(L):
        pi, chi, _ = true_stats(tree, nd, s, p)
        chi0 = min(chi0, chi)
        check("Thm 12(b.iv) lattice: leaf spread = |q| delta sqrt((a^2-1)/12)", abs(math.sqrt(float(q @ nd["Sig"] @ q)) - sigL) <= 1e-9 * max(1, sigL))
        check("Thm 12(b.iv) lattice: sigma_V = MV", abs(nd["sV"] - MV) <= 1e-9)
        check("Thm 12(b.iv) lattice: chi >= min(sigma_L,1)/sqrt2", leq(min(sigL, 1) / math.sqrt(2), chi))
    for l in range(L):                                      # mixing inequality for chi
        for nd in tree.level(l):
            _, chi, _ = true_stats(tree, nd, s, p)
            kids = [tree.node(l + 1, 2 * nd["c"]), tree.node(l + 1, 2 * nd["c"] + 1)]
            st = [true_stats(tree, k, s, p) for k in kids]
            tot = sum(x[0] for x in st)
            check("Thm 12(b.iii): sqrt(1+chi_C^2) >= sum pi_i sqrt(1+chi_i^2)",
                  leq(sum(x[0] / tot * math.sqrt(1 + x[1] ** 2) for x in st), math.sqrt(1 + chi * chi)))
    delta = eps / (MV * min(chi0, 1.0))
    ps = np.sort(p)[::-1].cumsum()
    need = int(np.searchsorted(ps, 1 - delta - 1e-12) + 1) if delta < 1 else 0
    res = {}
    for rule in ("level", "best", "greedy"):
        for mode in ("close", "prune"):
            r = run_alg2(tree, q, eps, 0, rule, mode, MV)
            check("Thm 12(b.iii): certified error <= eps", leq(float(np.linalg.norm(r["O"] - O)), eps))
            mass = 0.0
            for it, e in zip(r["items"], r["eta"]):
                pi, chi, _ = true_stats(tree, it["nd"], s, p)
                if it["exact"]:
                    mass += pi
                else:
                    check("Thm 12(b.iii): eta(C) >= pi_C min(sigma_V chi_C, MV)", leq(pi * min(it["nd"]["sV"] * chi, MV), e))
            if delta < 1:
                check("Thm 12(b.iii): opened mass >= 1-delta and rows >= N_{1-delta}(p)",
                      mass >= 1 - delta - 1e-9 and r["rows"] >= need, (rule, mode, mass, 1 - delta, r["rows"], need))
            res[(rule, mode)] = (r["rows"], r["evals"])
    Y = max(2 * math.sqrt(3) * MV / eps, 4 * math.sqrt(d) * (MV / eps) ** (1 / 3))
    nplus, nminus = b * (beta * Y) ** d, b * (beta * MV / (4 * math.sqrt(2) * eps)) ** d
    if eps <= MV / (2 * math.sqrt(2)):
        if n <= nminus:
            check("Thm 12(b.iv): n <= n_- forces delta <= 1/2", delta <= 0.5 + 1e-12)
            for k, v_ in res.items():
                check("Thm 12(b.iv): n <= n_-: rows >= N_{1/2}(p) >= n e^{-2 sqrt(d) beta}/2",
                      v_[0] >= int(np.searchsorted(ps, 0.5 - 1e-12) + 1) >= 0.5 * n * math.exp(-2 * math.sqrt(d) * beta))
    if eps <= MV and n >= nplus:
        t = max(0, math.ceil(math.log2(beta * Y) - 1e-12))
        v_ = res[("level", "close")]
        check("Thm 12(b.iv): n >= n_+: level-order closes with < 2(2 max(1,beta Y))^d evaluations, no row",
              v_[0] == 0 and v_[1] <= 2 ** (d * t + 1) - 1 < 2 * (2 * max(1.0, beta * Y)) ** d, (v_, d, t))
    # indistinguishability: negating the values of the unopened leaves keeps every node summary
    keep = RNG.random(2 ** L) < 0.3
    V2 = tree.V.copy()
    diff = np.zeros(2)
    for c in np.flatnonzero(~keep):
        nd = tree.node(L, c)
        V2[nd["a"]:nd["b"]] *= -1
        diff += 2 * p[nd["a"]:nd["b"]] @ tree.V[nd["a"]:nd["b"]]
    t2 = Tree(K, np.zeros((n, 1)), R, L)
    t2.V = V2
    O2 = dense(t2, q)[0]
    check("Remark 5.7(2): outputs differ by 2 sum pi_C mu_C", np.linalg.norm((O - O2) - diff) <= 1e-9)
    for l in range(L + 1):
        for nd in tree.level(l):
            n2 = t2.node(l, nd["c"])
            Vt, Vt2 = tree.V[nd["a"]:nd["b"]] - nd["vb"], V2[nd["a"]:nd["b"]] - n2["vb"]
            check("Remark 5.7(2): node value summaries unchanged", np.allclose(nd["vb"], n2["vb"]) and np.allclose(Vt.T @ Vt, Vt2.T @ Vt2))
    return dict(n=n, b=b, sigL=sigL, chi0=chi0, delta=delta, need=need, res=res, n_minus=nminus, n_plus=nplus)


def test_first_order(quick):
    """Theorem 12(b.v): prices for every box and order-one runs on both sides of the crossover."""
    rng = np.random.default_rng(20261212)  # independent of the order-zero and cap experiments
    # An exact affine fit need not give an exact first-order Gibbs mean.
    K = np.array([[-1.0], [1.0]])
    affine = Tree(K, K, 1.0, 0)
    root = affine.node(0, 0)
    check("Thm 12(a.i): two-point diameter equality", abs(root["sV"] - diam(K) / 2) < 1e-14)
    for q in (0.1, 0.5, 1.0, 4.0, 12.0):
        est = evaluate(root, np.array([q]), 1)["mu"][0]
        exact = dense(affine, np.array([q]))[0][0]
        check("Thm 11(i): affine values, nonzero first-order gap",
              abs(est - q / math.cosh(q)) < 1e-12 and est < exact and abs(exact - math.tanh(q)) < 1e-12)
    grids = [(1, 16, 2), (2, 8, 2), (3, 8, 2), (4, 4, 2), (2, 16, 4), (3, 8, 4), (4, 8, 4)]
    regimes = dict(resolved=0, intermediate=0, necessary=0)
    for d, g, a in grids[:2 if quick else None]:
        ax = -1 + (2 * np.arange(g) + 1) / g
        K = np.stack(np.meshgrid(*([ax] * d), indexing="ij"), -1).reshape(-1, d)
        b, L = a ** d, d * int(math.log2(g // a))
        tree = Tree(K, np.zeros((len(K), 1)), 1.0, L)
        M = float(rng.uniform(0.5, 3.0))
        for lo, hi in zip(tree.lo[L], tree.hi[L]):
            tree.V[lo:hi, 0] = M * rng.permutation(np.repeat([-1, 1], b // 2))
        for alpha in (1 / 8, 1 / 32, 1 / 256):
            eps = alpha * M
            for ratio in (0.25, 0.5, 2.0, 8.0, 12.0):
                t = ratio * math.sqrt(alpha)
                beta = t * (g / a) / math.sqrt(d)
                price = M * t * t / (16 + 2 * t * t)
                for axis in (False, True):
                    q = np.eye(d)[0] if axis else rng.standard_normal(d)
                    q *= beta / np.linalg.norm(q)
                    O, _, p = dense(tree, q)
                    regime = "resolved" if ratio <= 0.5 else "necessary" if ratio >= 8 else "intermediate"
                    regimes[regime] += 1
                    for depth in range(L + 1):
                        for nd in tree.level(depth):
                            it = evaluate(nd, q, 1)
                            km, _, u = bracket(it["sig"] ** 2, it["th"], nd["m"])
                            check("Thm 12(b.v): ball and Samuelson caps >= t/2", leq(t / 2, u))
                            check("Thm 12(b.v): exp(kappa-) <= 1 + xi(u)", leq(math.exp(km), 1 + xi(u)))
                            check("Thm 12(b.v): order-one price floor", leq(price, it["e"]))
                            mu = open_leaf(tree, nd, q)["mu"]
                            check("Thm 11(i): order-one mean error <= e1", leq(np.linalg.norm(mu - it["mu"]), it["e"]))
                    if ratio <= 0.5:
                        leaves = [evaluate(nd, q, 1) for nd in tree.level(L)]
                        _, eta = certificate(leaves, "close", M)
                        bound = M * (0.5 * t ** 3 + 1.2 * t ** 2)
                        check("Thm 12(b.v): leaf certificate <= bound <= epsilon", leq(eta.sum(), bound) and leq(bound, eps))
                    for rule in ("level", "best", "greedy"):
                        r = run_alg2(tree, q, eps, 1, rule, "close", M)
                        cold = sum(p[it["nd"]["a"]:it["nd"]["b"]].sum() for it in r["items"] if not it["exact"])
                        check("Thm 12(b.v): actual error <= certificate <= epsilon",
                              leq(np.linalg.norm(O - r["O"]), r["cert"]) and leq(r["cert"], eps))
                        check("Thm 12(b.v): charged cold mass <= certificate", leq(price * cold, r["cert"]))
                        if ratio >= 8:
                            check("Thm 12(b.v): t >= 8 sqrt(alpha) forces half mass", leq(2 * eps, price) and leq(cold, 0.5))
                        if ratio <= 0.5 and rule == "level":
                            check("Thm 12(b.v): t <= sqrt(alpha)/2 closes without reads", r["rows"] == 0)
    return regimes


def test_positive_price(trials):
    """Theorem 11(i), Eq. (21a): arbitrary centred scores and vector values, not product nodes."""
    rng = np.random.default_rng(20261213)
    for i in range(trials):
        m = int(rng.integers(1, 65))
        x = rng.standard_normal(m) ** 3
        x -= x.mean()
        x *= (0.0 if i % 19 == 0 else 10 ** rng.uniform(-5, 1.7)) / max(np.abs(x).max(), 1e-14)
        V = rng.standard_normal((m, 5)) + rng.normal(size=5)
        if i % 23 == 0:
            V[:] = V[0]
        vbar = V.mean(0)
        Vc = V - vbar
        radius, M = np.linalg.norm(Vc, axis=1).max(), np.linalg.norm(V, axis=1).max()
        w, rem = np.exp(x), np.expm1(x) - x
        kappa = math.log(w.mean())
        km, kp, _ = bracket(float(x @ x / m), float(np.abs(x).max() * rng.uniform(1, 1.5)), m)
        g, mu = x @ Vc / m, (w / w.sum()) @ V
        A, a = math.exp(-kappa), (math.exp(-km) + math.exp(-kp)) / 2
        diff = mu - vbar - A * g
        price, upper = -radius * math.expm1(-kappa), -radius * math.expm1(-kp)
        check("Thm 11(i) positive remainder and mean", rem.min() >= -1e-15 and
              math.isclose(rem.mean(), math.expm1(kappa), rel_tol=1e-12, abs_tol=1e-12))
        check("Thm 11(i) stored-mean radius bound", leq(radius, M + np.linalg.norm(vbar)))
        check("Thm 11(i) exact remainder identity", np.linalg.norm(diff - A * (rem @ Vc / m)) <= 2e-12 * M)
        check("Thm 11(i) exact radius price", leq(np.linalg.norm(diff), price) and leq(price, upper))
        raw = mu - A * (vbar + g)
        check("Corollary: uncentred remainder identity", np.linalg.norm(raw - A * (rem @ V / m)) <= 2e-12 * M)
        check("Corollary: uncentred radius price", leq(np.linalg.norm(raw), -M * math.expm1(-kappa)))
        coeff = (math.exp(-km) - math.exp(-kp)) / 2
        check("Thm 11(i) bracketed radius price", leq(np.linalg.norm(mu - vbar - a * g),
                                                     coeff * np.linalg.norm(g) + upper))


def log_sinhc(x):
    """log(sinh(x)/x), even and continuous at zero, without overflow on large tilts."""
    y = abs(float(x))
    if y < 0.02:
        z = y * y
        return z * (1/6 + z * (-1/180 + z * (1/2835 - z/37800)))
    return y + math.log(-math.expm1(-2 * y)) - math.log(2 * y)


def product_cgf(m, x):
    return math.fsum(log_sinhc(m * z) - log_sinhc(z) for z in x)


def test_uniform_axes(trials):
    """Eq. (31a): compare the analytic CGF with a direct sum, including non-dyadic sizes."""
    rng = np.random.default_rng(20261214)
    cases = [(m, x) for m in (1, 2, 3, 4, 5, 17, 32, 61, 256, 1023, 4096)
             for x in (0.0, 1e-10, -1e-7, 0.001, -0.05, 1.0, -3.0, 1200.0)]
    cases += [(int(rng.integers(1, 257)), rng.choice([-1, 1]) * 10 ** rng.uniform(-9, 2))
              for _ in range(trials)]
    for m, x in cases:
        values = x * (2 * np.arange(m) + 1 - m)
        # Independent reference: symmetric paired exponentials near zero, shifted sum otherwise.
        if np.abs(values).max() < 0.5:
            ref = math.log1p(2 * np.mean(np.sinh(values / 2) ** 2))
        else:
            ref = values.max() + math.log(np.exp(values - values.max()).mean())
        kappa = product_cgf(m, [x])
        half = (m * m - 1) * x * x / 6
        check("Corollary: uniform log-sinh formula", math.isclose(kappa, ref, rel_tol=3e-11, abs_tol=1e-29), (m, x))
        check("Corollary: uniform variance proxy", math.isclose(half, (values @ values) / (2 * m),
              rel_tol=2e-13, abs_tol=1e-29) and leq(ref, half), (m, x))
        if m == 1 or x == 0:
            check("Corollary: one point or zero tilt", ref == kappa == half == 0.0)


def close_product(m, delta, q, M, centres, means, mixed):
    """Summary-only order-one rule. One shared CGF evaluation per depth; no row arrays."""
    kappa = product_cgf(m, delta * q)
    logits = centres @ q
    log_z = len(q) * math.log(m) + logits + kappa
    shares = np.exp(logits - logits.max())
    shares /= shares.sum()
    estimates = math.exp(-kappa) * (means + mixed @ q)
    return kappa, log_z, shares, estimates, shares @ estimates, -M * math.expm1(-kappa)


def test_product_grid(quick):
    """All dyadic cube levels: exact masses, the dense output, and the least eligible depth."""
    rng = np.random.default_rng(20261215)
    grids = [(1, 32, 2), (2, 16, 2), (2, 16, 4), (3, 8, 2), (3, 16, 4), (4, 8, 2), (5, 4, 2), (6, 4, 2)]
    report = dict(frontiers=0, cubes=0, certified=0, at_threshold=0, max_error_ratio=0.0)
    M = 1.5
    for d, g, a in grids[:2 if quick else None]:
        n, b, cycles = g ** d, a ** d, int(math.log2(g // a))
        R = (0.5, 1.0, 2.0)[d % 3]
        axis = R * (-1 + (2 * np.arange(g) + 1) / g)
        K = np.stack(np.meshgrid(*([axis] * d), indexing="ij"), -1).reshape(n, d)
        for family in ("signs", "centred", "arbitrary"):
            tree = Tree(K, np.zeros((n, 3)), R, d * cycles)
            for lo, hi in zip(tree.lo[-1], tree.hi[-1]):
                if family == "signs":
                    tree.V[lo:hi, 0] = M * rng.permutation(np.repeat([-1, 1], b // 2))
                elif family == "centred":
                    v = rng.normal(size=(b // 2, 3))
                    v *= M / np.linalg.norm(v, axis=1, keepdims=True)
                    tree.V[lo:hi] = rng.permutation(np.vstack((v, -v)))
                else:
                    v = rng.normal(size=(b, 3)) + rng.normal(size=3)
                    tree.V[lo:hi] = v * (M * rng.random((b, 1)) / np.linalg.norm(v, axis=1, keepdims=True))
            for j, beta in enumerate((0.0, 1e-5, 0.125, 1.0, 1.0, 3.0, 12.0, 48.0)):
                q = np.eye(d)[0] if j == 3 else rng.normal(size=d)
                q *= beta / (R * np.linalg.norm(q))
                O, scores, p = dense(tree, q)
                prices = []
                for t in range(cycles + 1):
                    nodes = tree.level(d * t)
                    m, u = g // 2 ** t, beta / 2 ** t
                    report["frontiers"] += 1
                    report["cubes"] += len(nodes)
                    centres = np.stack([nd["kb"] for nd in nodes])
                    means = np.stack([nd["vb"] for nd in nodes])
                    mixed = np.stack([nd["Svk"] for nd in nodes])
                    kap, lz, pi, pred, est, price = close_product(m, R / g, q, M, centres, means, mixed)
                    prices.append(price)
                    # Dense reference, separate from the query rule above.
                    sb = scores.reshape(len(nodes), m ** d)
                    v = tree.V.reshape(len(nodes), m ** d, 3)
                    w = np.exp(sb - sb.max(axis=1, keepdims=True))
                    mu = np.einsum("ij,ijk->ik", w / w.sum(1, keepdims=True), v)
                    ref_z = sb.max(1) + np.log(w.sum(1))
                    ref_k = ref_z - d * math.log(m) - sb.mean(1)
                    half = (1 - 1 / m ** 2) * u ** 2 / 6
                    check("Corollary: all cubes and bounded values", len(nodes) == 2 ** (d*t) and m >= a and
                          leq(np.linalg.norm(v, axis=2).max(), M))
                    raw_g = np.einsum("ij,ijk->ik", sb - sb.mean(1, keepdims=True), v) / m ** d
                    check("Corollary: mixed response translation", np.allclose(mixed @ q, raw_g, rtol=2e-12, atol=2e-13))
                    if family != "arbitrary":
                        check("Corollary: balanced specialization", np.max(np.abs(means)) < 2e-13 and
                              np.allclose(pred, math.exp(-kap) * raw_g, rtol=2e-12, atol=2e-13))
                    check("Corollary: product CGF and mass", np.allclose(ref_k, kap, atol=2e-12, rtol=1e-12) and
                          np.allclose(ref_z, lz, atol=2e-12, rtol=1e-12))
                    check("Corollary: exact centre shares", np.allclose(p.reshape(len(nodes), -1).sum(1), pi,
                          atol=2e-13, rtol=1e-12))
                    check("Corollary: product half-variance", np.allclose(sb.var(1) / 2, half, rtol=1e-11, atol=1e-14)
                          and leq(kap, half) and (half < u**2 / 6 if beta else kap == half == 0))
                    check("Corollary: local order-one closure", leq(np.linalg.norm(mu - pred, axis=1).max(), price))
                    items = [dict(lzm=z, lzp=z, mu=y, e=price, exact=False) for z, y in zip(lz, pred)]
                    old, eta = certificate(items, "close", M)
                    check("Corollary: exact-mass minimax frontier", np.allclose(est, old, rtol=1e-12, atol=2e-13)
                          and np.allclose(eta, price * pi, rtol=1e-12, atol=2e-13))
                    err = np.linalg.norm(est - O)
                    check("Corollary: global error <= price <= M kappa <= M u^2/6",
                          leq(err, price) and leq(price, M * kap) and leq(M * kap, M * u**2 / 6))
                    if price > 1e-10:
                        report["max_error_ratio"] = max(report["max_error_ratio"], float(err / price))
                # Include both sides of the threshold and exact dyadic equalities at beta = 1.
                for eps in (0.01, 0.05, 0.25, 1.0, 0.25 / 4 ** cycles, 0.25 / 4 ** (cycles + 1)):
                    base = beta * math.sqrt(M / (6 * eps))
                    t = 0
                    while 2 ** t < base:
                        t += 1
                    check("Corollary: depth exists iff n >= b base^d", (t <= cycles) == (n >= b * base ** d))
                    if t <= cycles:
                        report["certified"] += 1
                        report["at_threshold"] += int(n == b * base ** d)
                        check("Corollary: least level and frontier count", (t == 0 or 2 ** (t-1) < base) and
                              2 ** (d*t) < (2 * max(1.0, base)) ** d)
                        check("Corollary: zero-read threshold", leq(prices[t], M * (beta / 2**t)**2 / 6) and
                              leq(M * (beta / 2**t)**2 / 6, eps))
    # Factorized tests in high dimension require no materialization of the lattice.
    for d in (11, 12, 16, 32, 128, 1024):
        for alpha in (1e-6, 0.01, 1 / 8):
            u = math.sqrt(6 * alpha)
            x = rng.normal(size=d)
            x *= u / (2 * np.linalg.norm(x))  # two sites per coordinate
            k = product_cgf(2, x)
            ball = u * math.sqrt(d)
            check("Corollary: product and ball regimes overlap at d >= 11",
                  leq(-math.expm1(-k), alpha) and leq(8 * math.sqrt(alpha), ball) and
                  leq(2 * alpha, ball**2 / (16 + 2 * ball**2)))
    return report


def test_floor(d, n, b, R=1.0):
    """Lemma 5.5: upper regularity on balls forces tr Sigma_C >= R^2 (m/(2 Lambda n))^{2/d} / 2."""
    K = ball(n, d, R)
    L = max(1, math.ceil(math.log2(n / b)))
    tree = Tree(K, np.zeros((n, 1)), R, L)
    nodes = [nd for l in range(max(0, L - 3), L + 1) for nd in tree.level(l) if nd["m"] >= 2]
    r0 = R * (min(nd["m"] for nd in nodes) / (4.0 * n)) ** (1 / d)
    lam = 1.0
    dists = []
    for nd in nodes:
        dd = np.sort(np.linalg.norm(tree.K - nd["kb"], axis=1))
        dists.append(dd)
        i = np.arange(1, n + 1)
        okr = dd >= r0
        lam = max(lam, float((i[okr] / (n * (dd[okr] / R) ** d)).max()), float((dd < r0).sum() / (n * (r0 / R) ** d)))
    for nd, dd in zip(nodes, dists):
        rho = R * (nd["m"] / (2 * lam * n)) ** (1 / d)
        tr = float(np.trace(nd["Sig"]))
        if rho >= r0:
            check("Lemma 5.5: at most m/2 keys within rho of the node mean", (dd < rho).sum() <= nd["m"] / 2 + 1e-9)
            check("Lemma 5.5: tr Sigma_C >= rho^2/2", leq(0.5 * rho * rho, tr), (nd["m"], tr, rho))
    return lam


def main():
    quick = "--quick" in sys.argv
    t0 = time.time()
    rep = {}
    test_scalars(4000 if quick else 40000)
    test_hierarchy()
    test_cap(100000 if quick else 400000)
    A = []
    for d, n, L, beta, kind, eps in [
            (1, 2048, 9, 2.0, "lip", 0.02), (1, 4096, 10, 6.0, "lip", 0.05), (1, 4096, 9, 1.0, "bdd", 0.2),
            (2, 4096, 10, 1.0, "lip", 0.03), (2, 8192, 11, 3.0, "lip", 0.3), (2, 8192, 10, 0.5, "bdd", 0.4),
            (3, 8192, 11, 0.5, "lip", 0.05), (3, 8192, 10, 1.5, "lip", 0.4), (3, 4096, 9, 0.25, "bdd", 0.45),
            (4, 8192, 10, 0.3, "lip", 0.1)][:(4 if quick else None)]:
        for rep_ in range(1 if quick else 3):
            A.append(dict(d=d, n=n, beta=beta, kind=kind, eps=eps, out={str(k): v for k, v in test_a(d, n, L, beta, kind, eps).items()}))
    rep["a"] = A
    for n in (1024, 4096, 16384):                           # n-independence at fixed beta
        o = test_a(2, n, 9, 1.0, "lip", 0.05)
        rep.setdefault("a_n_independence", []).append(dict(n=n, out={str(k): v for k, v in o.items()}))
    B = []
    for d, n, b, beta, eps in [(2, 4096, 16, 400.0, 0.05), (2, 8192, 16, 2000.0, 0.01), (3, 8192, 16, 300.0, 0.05),
                               (3, 8192, 32, 3000.0, 0.1), (4, 8192, 32, 500.0, 0.05), (2, 4096, 16, 30.0, 0.05),
                               (5, 8192, 32, 1000.0, 0.05)][:(3 if quick else None)]:
        for rep_ in range(1 if quick else 3):
            B.append(dict(d=d, n=n, b=b, beta=beta, eps=eps, **test_b(d, n, b, beta, eps)))
    rep["b"] = B
    S = []
    for d in (2, 3):                                         # scaling of opened rows in the resolved regime
        for n in (1024, 2048, 4096, 8192, 16384)[:(3 if quick else None)]:
            b = 16
            tau = math.log(2 * n / 0.05)
            rr = [test_b(d, n, b, tau * (n / b) ** (1 / d), 0.05) for _ in range(2 if quick else 6)]
            S.append(dict(d=d, n=n, rows=float(np.mean([x["rows"] for x in rr])), bound=float(np.mean([x["bound"] for x in rr])),
                          capbound=float(np.mean([x["capbound"] for x in rr]))))
    for d in (2, 3):
        xs = [(math.log(x["n"]), math.log(max(x["rows"], 1))) for x in S if x["d"] == d]
        slope = float(np.polyfit([x[0] for x in xs], [x[1] for x in xs], 1)[0])
        S.append(dict(d=d, fitted_exponent=slope, theorem_exponent=(d - 1) / (2 * d)))
    rep["b_scaling"] = S
    Lt = []
    for d, g, a, beta, eps, axis in [(2, 16, 2, 6.0, 0.05, False), (2, 16, 2, 6.0, 0.05, True), (2, 32, 2, 3.0, 0.1, False),
                                     (2, 32, 4, 12.0, 0.02, False), (3, 8, 2, 4.0, 0.05, False), (3, 8, 2, 1.0, 0.3, True),
                                     (2, 32, 2, 0.5, 0.45, False), (2, 16, 4, 25.0, 0.05, True),
                                     (2, 64, 2, 0.6, 0.3, False), (2, 64, 2, 0.6, 0.3, True), (3, 16, 2, 0.5, 0.35, False),
                                     (1, 256, 2, 4.0, 0.3, True), (2, 32, 2, 40.0, 0.3, False), (3, 8, 2, 20.0, 0.2, True),
                                     (1, 1024, 2, 30.0, 0.3, True)][:(3 if quick else None)]:
        o = test_lattice(d, g, a, beta, eps, axis)
        o["res"] = {"%s/%s" % k: v for k, v in o["res"].items()}
        Lt.append(dict(d=d, g=g, a=a, beta=beta, eps=eps, axis=axis, **o))
    rep["lattice"] = Lt
    rep["order_one"] = test_first_order(quick)
    test_positive_price(400 if quick else 4000)
    test_uniform_axes(300 if quick else 3000)
    rep["product_grid"] = test_product_grid(quick)
    rep["floor_lambda"] = [test_floor(d, 8192, 32) for d in ((2, 3) if quick else (2, 3, 4, 6))]
    rep["checks"] = {k: dict(cases=v[0], counterexamples=v[1]) for k, v in STAT.items()}
    rep["seconds"] = round(time.time() - t0, 1)
    tot, bad = sum(v[0] for v in STAT.values()), sum(v[1] for v in STAT.values())
    w = max(len(k) for k in STAT)
    for k, v in STAT.items():
        print("%-*s  cases %8d  counterexamples %d" % (w, k, v[0], v[1]))
    print("\nTOTAL %d checks, %d counterexamples, %.1f s" % (tot, bad, time.time() - t0))
    for f in FAIL:
        print("FAIL", f)
    if not quick:
        out_path = pathlib.Path(__file__).resolve().parents[1] / "results" / "verify_thm12_results.json"
        out_path.parent.mkdir(parents=True, exist_ok=True)
        with open(out_path, "w", encoding="utf-8") as fh:
            json.dump(rep, fh, indent=1, default=float)
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
