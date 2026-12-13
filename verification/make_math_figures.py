#!/usr/bin/env python3
"""Vector figures for The Geometry of Certified Softmax Attention.

Run with zero or more names from FIGURES, or no arguments for all figures.
"""
from __future__ import annotations

import hashlib
import math
import string
import sys
from pathlib import Path

import numpy as np
import matplotlib

matplotlib.use("pdf")
import matplotlib.pyplot as plt
from matplotlib.backends import backend_pdf
from matplotlib.colors import to_rgb
from matplotlib.patches import Circle, Ellipse, FancyArrowPatch, Polygon, Rectangle


def _stable_subset_prefix(charset) -> str:
    """Six letters naming a font subset, a function of the glyphs used and of nothing else.

    Matplotlib derives the tag from hash() of a dict view, which is the address of the object
    and changes from run to run; with this replacement a rebuild gives the same bytes.
    """
    digest = hashlib.sha1(repr(sorted(map(repr, charset))).encode()).digest()
    n = int.from_bytes(digest[:8], "big")
    letters = []
    for _ in range(6):
        n, r = divmod(n, 26)
        letters.append(string.ascii_uppercase[r])
    return "".join(letters) + "+"


backend_pdf.PdfFile._get_subset_prefix = staticmethod(_stable_subset_prefix)

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "paper" / "figures"
OUT.mkdir(parents=True, exist_ok=True)

# ----------------------------------------------------------------------------
# House style
# ----------------------------------------------------------------------------
TEXTWIDTH = 6.30          # original canvas width in inches

INK = "#1A2233"           # text, axes, exact reference curves
NAVY = "#1B2A49"
COBALT = "#24509A"        # scores and upper bounds
CRIMSON = "#A23B48"       # signed values and nuclear norm
TEAL = "#1F7A74"          # lower bounds, constructions
PLUM = "#6E3A7C"          # derived gaps, brackets
GRAY = "#6C7480"
RULE = "#B9BFC9"          # hairlines


def tint(color: str, amount: float) -> tuple[float, float, float]:
    """Blend `color` towards white; amount = share of the colour kept."""
    r, g, b = to_rgb(color)
    return (1 - amount + amount * r, 1 - amount + amount * g, 1 - amount + amount * b)


# At 6.30 inches the canvas is reduced by 6/6.30 in the printed article.
FS_NOTE = 9.6     # labels remain above 9 pt at the JMLR text width
FS_TAG = 10.0     # panel headings

plt.rcParams.update({
    "text.usetex": True,
    "text.latex.preamble": r"\usepackage{amsmath,amssymb}",
    "font.family": "serif",
    "font.size": FS_NOTE,
    "axes.labelsize": FS_NOTE,
    "axes.titlesize": FS_TAG,
    "xtick.labelsize": FS_NOTE,
    "ytick.labelsize": FS_NOTE,
    "legend.fontsize": FS_NOTE,
    "text.color": INK,
    "axes.labelcolor": INK,
    "axes.edgecolor": INK,
    "xtick.color": INK,
    "ytick.color": INK,
    "axes.linewidth": 0.5,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "axes.grid": False,
    "axes.labelpad": 3.0,
    "xtick.direction": "out",
    "ytick.direction": "out",
    "xtick.major.size": 2.6,
    "ytick.major.size": 2.6,
    "xtick.minor.size": 1.5,
    "ytick.minor.size": 1.5,
    "xtick.major.width": 0.5,
    "ytick.major.width": 0.5,
    "xtick.minor.width": 0.4,
    "ytick.minor.width": 0.4,
    "xtick.major.pad": 2.2,
    "ytick.major.pad": 2.2,
    "lines.linewidth": 1.2,
    "lines.solid_capstyle": "round",
    "lines.dash_capstyle": "butt",
    "patch.linewidth": 0.6,
    "legend.frameon": False,
    "pdf.fonttype": 42,
    "pdf.compression": 9,
    "savefig.transparent": False,
})

PROBLEMS: list[int] = []  # label problems found by check_text, per figure

DASH = (0, (3.2, 2.0))    # continuations, bounds
DOT = (0, (1.0, 1.6))     # construction lines

def new_figure(height: float, width: float = TEXTWIDTH):
    return plt.figure(figsize=(width, height))


def axes_in(fig, left: float, bottom: float, width: float, height: float, **kw):
    """Axes placed in inches from the lower-left corner of the canvas."""
    fw, fh = fig.get_size_inches()
    return fig.add_axes([left / fw, bottom / fh, width / fw, height / fh], **kw)


def panel_tag(ax, tag: str, title: str = "", dx: float = 0.0, dy: float = 7.0):
    """'(a) title' set flush left above an axes; (dx, dy) in points from its top-left corner
    to the baseline, so that tags of neighbouring panels share one baseline."""
    label = rf"\textbf{{({tag})}}" + (rf"\enspace {title}" if title else "")
    ax.annotate(label, xy=(0, 1), xycoords="axes fraction", xytext=(dx, dy),
                textcoords="offset points", ha="left", va="baseline", fontsize=FS_TAG)


def page_angle(ax, p0, p1) -> float:
    """Angle in degrees, on the page, of the segment p0 -> p1 given in data coordinates.
    Call after the limits and scales of `ax` are final."""
    (x0, y0), (x1, y1) = ax.transData.transform([p0, p1])
    return math.degrees(math.atan2(y1 - y0, x1 - x0))


def vec(ax, p0, p1, color=INK, lw=0.9, head=4.5, zorder=5, ls="-", shrinkA=0, shrinkB=0):
    """A vector with a small, sharp head."""
    a = FancyArrowPatch(p0, p1, arrowstyle="-|>,head_length=1.0,head_width=0.36",
                        mutation_scale=head, color=color, lw=lw, linestyle=ls,
                        shrinkA=shrinkA, shrinkB=shrinkB, zorder=zorder,
                        joinstyle="miter", capstyle="butt")
    ax.add_patch(a)
    return a


def leader(ax, p_text, p_target, color=GRAY, lw=0.45, zorder=4):
    ax.plot([p_text[0], p_target[0]], [p_text[1], p_target[1]], color=color, lw=lw,
            zorder=zorder, solid_capstyle="butt")


def check_text(fig, name: str) -> int:
    """Check the print-size bounding boxes of all labels, including rotated text."""
    fig.draw_without_rendering()               # axis labels are only placed by a draw
    renderer = fig._get_renderer()
    width, height = fig.bbox.width, fig.bbox.height
    items = []
    for ax in fig.axes:
        texts = list(ax.texts)
        if ax.axison:
            texts += [ax.xaxis.label, ax.yaxis.label]
            texts += ax.get_xticklabels() + ax.get_yticklabels()
        for t in texts:
            if t.get_visible() and t.get_text().strip():
                items.append((t.get_text(), t.get_window_extent(renderer)))
    bad = 0
    for text, bb in items:
        if bb.x0 < -0.5 or bb.y0 < -0.5 or bb.x1 > width + 0.5 or bb.y1 > height + 0.5:
            print(f"    !! {name}: label off the canvas: {text!r}")
            bad += 1
    for i, (ta, a) in enumerate(items):
        for tb, b_ in items[i + 1:]:
            if min(a.x1, b_.x1) - max(a.x0, b_.x0) > 0.4 and min(a.y1, b_.y1) - max(a.y0, b_.y0) > 0.4:
                print(f"    !! {name}: labels overlap: {ta!r} / {tb!r}")
                bad += 1
    return bad


def save(fig, name: str, dpi: int = 600):
    pdf = OUT / f"{name}.pdf"
    PROBLEMS.append(check_text(fig, name))
    fig.savefig(pdf, dpi=dpi, metadata={"CreationDate": None, "ModDate": None,
                               "Creator": None, "Producer": None})
    plt.close(fig)
    print(f"  {pdf.name} ({pdf.stat().st_size:,} bytes)")


def _halton(n: int, base: int) -> np.ndarray:
    out = np.zeros(n)
    for i in range(n):
        f, r, k = 1.0, 0.0, i + 1
        while k > 0:
            f /= base
            r += f * (k % base)
            k //= base
        out[i] = r
    return out


def _slab_cloud(m=64, a=2.3, b=0.62, p=6.0, rot_deg=27.0, skip=0):
    """m low-discrepancy points in the rounded slab |x/a|^p + |y/b|^p <= 1, rotated.

    The block is point-symmetric (m/2 points and their reflections), so its mean is the
    origin and every envelope below is centred there: h(q) = h(-q) for all of them.
    """
    u, v = 2 * _halton(4000, 2) - 1, 2 * _halton(4000, 3) - 1
    keep = np.abs(u)**p + np.abs(v)**p <= 1.0
    half = np.column_stack([a * u[keep], b * v[keep]])[skip:skip + m // 2]
    pts = np.vstack([half, -half])
    t = math.radians(rot_deg)
    rot = np.array([[math.cos(t), -math.sin(t)], [math.sin(t), math.cos(t)]])
    return pts @ rot.T


def fig_schatten():
    """A block C of 64 keys in the plane and four envelopes that contain it.  The support
    function h_K(q) = max_{x in K} <q, x - mean> is the distance from the mean to the
    supporting line with normal q.  For an ellipsoid h_M(q)^2 = q'Mq, and over isotropic
    unit q:  E h_M^2 = tr(M)/2 >= (tr Sigma^{1/2})^2 / 2 = r_eff * E sigma_C(q)^2.

    The proof averages the containment: every enclosing ellipsoid has tr(M^{-1} Sigma) <= 1,
    and the least trace under that one constraint is attained by M0 = tr(Sigma^{1/2}) Sigma^{1/2}.
    M0 (shaded) holds the keys only on average, and its r.m.s. half-width is the floor.
    """
    def clearance(pts):                        # distance of the keys from the q-arrow
        c = np.array([pts[:, 0].min(), pts[:, 1].max()])
        qd = c / np.linalg.norm(c)
        along = np.clip(pts @ qd, 0.0, 0.78)
        d = np.linalg.norm(pts - np.outer(along, qd), axis=1)
        return np.sort(d)[2]                   # the two keys nearest the centre excepted

    skip = max(range(40), key=lambda k: clearance(_slab_cloud(skip=k)))
    K = _slab_cloud(skip=skip)
    m = len(K)
    assert np.allclose(K.mean(axis=0), 0.0)
    S = K.T @ K / m
    ew, ev = np.linalg.eigh(S)
    ew, ev = ew[::-1], ev[:, ::-1]                    # lambda_1 >= lambda_2
    if ev[0, 0] < 0:
        ev[:, 0] *= -1
    major_deg = math.degrees(math.atan2(ev[1, 0], ev[0, 0]))
    powm = lambda e: ev @ np.diag(ew**e) @ ev.T
    quad = lambda A: np.einsum("ij,jk,ik->i", K, A, K)
    R1, Rs = quad(powm(-1.0)).max(), quad(powm(-0.5)).max()
    M1, Ms = R1 * S, Rs * powm(0.5)                   # Mahalanobis and square-root shapes
    # M-star of the theorem for isotropic unit queries (Sigma_Q = I/2): the least trace under
    # the averaged containment tr(M^{-1} S) <= 1.  The extremal law sits on its four vertices.
    M0 = np.sqrt(ew).sum() * powm(0.5)
    assert math.isclose(np.trace(np.linalg.inv(M0) @ S), 1.0)
    outside = int((quad(np.linalg.inv(M0)) > 1.0).sum())
    assert (outside, m) == (28, 64)
    atoms = np.array([sgn * math.sqrt(np.sqrt(ew).sum() * math.sqrt(ew[a])) * ev[:, a]
                      for a in (0, 1) for sgn in (1, -1)])
    mass = np.array([math.sqrt(ew[a]) / (2 * np.sqrt(ew).sum()) for a in (0, 1) for _ in (1, -1)])
    assert math.isclose(mass.sum(), 1.0) and np.allclose(mass @ atoms, 0.0)
    assert np.allclose(np.einsum("j,ja,jb->ab", mass, atoms, atoms), S)      # same covariance
    assert np.allclose(np.einsum("ij,jk,ik->i", atoms, np.linalg.inv(M0), atoms), 1.0)
    Rb = float(np.linalg.norm(K, axis=1).max())
    xmin, ymin = K.min(axis=0)
    xmax, ymax = K.max(axis=0)
    assert quad(np.linalg.inv(M1)).max() <= 1 + 1e-9 and quad(np.linalg.inv(Ms)).max() <= 1 + 1e-9

    phi = np.linspace(0.0, 180.0, 1441)               # angle of q from the major axis
    ang = np.radians(phi + major_deg)
    Q = np.column_stack([np.cos(ang), np.sin(ang)])
    qf = lambda A: np.sqrt(np.einsum("ij,jk,ik->i", Q, A, Q))
    h_m1, h_ms, h_m0, sig = qf(M1), qf(Ms), qf(M0), qf(S)
    h_box = (np.maximum(Q[:, 0] * xmax, Q[:, 0] * xmin)
             + np.maximum(Q[:, 1] * ymax, Q[:, 1] * ymin))
    h_ball = np.full_like(phi, Rb)
    rms = lambda h: math.sqrt(np.trapezoid(h**2, phi) / 180.0)
    assert math.isclose(xmin, -xmax) and math.isclose(ymin, -ymax)   # box centred at the mean
    rms_box = rms(h_box)
    spread = math.sqrt(ew.sum() / 2.0)
    floor = np.sqrt(ew).sum() / math.sqrt(2.0)
    reff = np.sqrt(ew).sum()**2 / ew.sum()
    levels = {"sqrt": rms(h_ms), "mahal": rms(h_m1), "ball": Rb, "box": rms_box}
    assert math.isclose(rms(sig), spread, rel_tol=1e-6)
    assert math.isclose(levels["sqrt"], math.sqrt(np.trace(Ms) / 2), rel_tol=1e-6)
    assert math.isclose(floor, math.sqrt(reff) * spread, rel_tol=1e-12)
    assert math.isclose(rms(h_m0), floor, rel_tol=1e-6)        # M0 attains the floor
    assert np.all(h_m0 > sig)
    assert floor < levels["sqrt"] < levels["mahal"] and floor < levels["ball"]
    # How far is the Sigma^{1/2} shape from the smallest-trace centred ellipse that contains
    # these 64 points?  (The theorem bounds all of them; this is only reported.)
    best = levels["sqrt"]
    for a_deg in np.linspace(major_deg - 6, major_deg + 6, 49):
        ca, sa = math.cos(math.radians(a_deg)), math.sin(math.radians(a_deg))
        xr, yr = K @ np.array([ca, sa]), K @ np.array([-sa, ca])
        for ratio in np.linspace(1.2, 4.0, 113):             # semi-axis ratio
            a2 = (xr**2 + ratio**2 * yr**2).max()            # x^2/a^2 + y^2/c^2 <= 1, a = ratio c
            best = min(best, math.sqrt((a2 + a2 / ratio**2) / 2))
    print("    schatten: r_eff = %.3f; RMS half-width / spread: floor %.3f, Sigma^1/2 %.3f, "
          "Sigma %.3f, box %.3f, ball %.3f" % (reff, floor / spread, levels["sqrt"] / spread,
                                              levels["mahal"] / spread, levels["box"] / spread,
                                              levels["ball"] / spread))
    print(f"    schatten: smallest centred enclosing ellipse found by search: {best / spread:.3f}"
          f" ({100 * (1 - best / levels['sqrt']):.1f}% below the Sigma^1/2 shape)")
    print(f"    schatten: M* leaves {outside} of {m} keys outside; dilation to enclose them all: "
          f"{levels['sqrt'] / floor:.3f}; masses of its extremal law: "
          + " ".join(f"{v:.3f}" for v in mass))

    fig = new_figure(2.56)
    ax = axes_in(fig, 0.02, 0.02, 3.02, 2.40)
    bx = axes_in(fig, 3.52, 0.44, 1.50, 1.80)
    cx = axes_in(fig, 5.06, 0.44, 1.20, 1.80)

    # --- (a) the block and its envelopes ----------------------------------------
    ax.set_aspect("equal")
    ax.axis("off")
    ax.add_patch(Rectangle((xmin, ymin), xmax - xmin, ymax - ymin, fc="none", ec=CRIMSON,
                           lw=0.8, zorder=2))
    ax.add_patch(Circle((0, 0), Rb, fc="none", ec=GRAY, lw=0.7, zorder=2))

    def ell(Mx, **kw):
        w, v = np.linalg.eigh(Mx)
        a_deg = math.degrees(math.atan2(v[1, 1], v[0, 1]))
        return Ellipse((0, 0), 2 * math.sqrt(w[1]), 2 * math.sqrt(w[0]), angle=a_deg, **kw)

    ax.add_patch(ell(M1, fc="none", ec=PLUM, lw=0.8, ls=DASH, zorder=3))
    ax.add_patch(ell(M0, fc=tint(TEAL, 0.20), ec="none", zorder=1))
    ax.add_patch(ell(M0, fc="none", ec=TEAL, lw=0.6, zorder=3))
    ax.add_patch(ell(Ms, fc="none", ec=COBALT, lw=1.2, zorder=4))
    ax.scatter(K[:, 0], K[:, 1], s=3.2, color=NAVY, lw=0, zorder=5)
    ax.scatter(atoms[:, 0], atoms[:, 1], s=62.0 * mass, color=TEAL, lw=0.5, edgecolor="white",
               zorder=6)                                  # area = probability, as in figure 3
    co = atoms[2] if atoms[2][1] < 0 else atoms[3]         # the lower co-vertex
    ax.text(*(co * (1.0 + 0.24 / np.linalg.norm(co)) + 0.33 * ev[:, 0]), r"$M^\star$", color=TEAL,
            fontsize=FS_NOTE, ha="center", va="center")

    # query direction: towards the empty corner of the box
    corner = np.array([xmin, ymax])
    qh = corner / np.linalg.norm(corner)
    hs_q = math.sqrt(qh @ Ms @ qh)
    hb_q = float(corner @ qh)
    foot = hs_q * qh
    touch = Ms @ qh / hs_q                               # contact point of the tangent line
    assert abs(touch @ qh - hs_q) < 1e-9
    e_t = (touch - foot) / np.linalg.norm(touch - foot)
    ax.plot([0, corner[0]], [0, corner[1]], color=INK, lw=0.45, zorder=6)
    ax.plot(*np.column_stack([touch + 0.42 * e_t, foot - 0.78 * e_t]), color=COBALT, lw=0.7,
            zorder=6)
    ax.plot(*np.column_stack([corner + 0.62 * e_t, corner - 0.78 * e_t]), color=CRIMSON, lw=0.7,
            zorder=6)
    ax.plot([touch[0]], [touch[1]], marker="o", ms=2.2, color=COBALT, zorder=7)
    for ft in (foot, corner):                            # right-angle marks
        e = 0.09
        ax.plot(*np.column_stack([ft - e * qh, ft - e * qh - e * e_t, ft - e * e_t]),
                color=INK, lw=0.4, zorder=6)
    vec(ax, (0, 0), tuple(0.66 * qh), color=INK, lw=0.9, head=4.2, zorder=8)
    ax.plot([0], [0], marker="o", ms=2.2, color=INK, zorder=9)
    ax.text(*(0.50 * qh - 0.19 * e_t), r"$q$", fontsize=FS_TAG, ha="center", va="center")
    ax.text(*(foot - 0.80 * e_t + np.array([0.06, 0.05])), r"$h_{M}(q)$", color=COBALT,
            fontsize=FS_NOTE, ha="left", va="center")
    ax.text(*(corner - 0.80 * e_t + np.array([-0.07, 0.04])), r"$h_{\mathrm{box}}(q)$",
            color=CRIMSON, fontsize=FS_NOTE, ha="right", va="center")
    # names on the shapes
    ax.text(xmax - 0.34, ymin + 0.07, r"box", color=CRIMSON, fontsize=FS_NOTE, ha="right",
            va="bottom")
    ba = math.radians(-58)
    ax.text(1.04 * Rb * math.cos(ba), 1.04 * Rb * math.sin(ba), r"ball", color=GRAY,
            fontsize=FS_NOTE, ha="left", va="top")
    w1 = math.sqrt(R1 * ew[0])
    ax.text(*(1.03 * w1 * ev[:, 0] + np.array([-0.15, 0.15])), r"$M\propto\Sigma_C$", color=PLUM,
            fontsize=FS_NOTE, ha="left", va="bottom")
    ax.text(0.0, -0.5 * (math.sqrt(Rs * math.sqrt(ew[1])) + Rb) - 0.12,
            r"$M\propto\Sigma_C^{1/2}$", color=COBALT, fontsize=FS_NOTE, ha="center",
            va="center")
    ax.set_xlim(-3.50, 3.50)
    ax.set_ylim(-2.48, 2.48 + 0.60)
    panel_tag(ax, "a", r"64 keys, four envelopes, and $M^\star$", dx=3,
              dy=7.0 - 72 * (2.42 - 2.24))
    print(f"    schatten: q at {math.degrees(math.atan2(qh[1], qh[0])) - major_deg:.1f} deg from "
          f"the major axis; h_box(q) = {hb_q:.3f}, h_M*(q) = {hs_q:.3f}, sigma_C(q) = "
          f"{math.sqrt(qh @ S @ qh):.3f}")

    # --- (b) support functions over all query directions -------------------------
    u = 1.0 / spread
    bx.plot(phi, h_ball * u, color=GRAY, lw=0.7, zorder=2)
    bx.plot(phi, h_box * u, color=CRIMSON, lw=0.8, zorder=3)
    bx.plot(phi, h_m1 * u, color=PLUM, lw=0.8, ls=DASH, zorder=3)
    bx.plot(phi, h_ms * u, color=COBALT, lw=1.2, zorder=4)
    bx.plot(phi, h_m0 * u, color=TEAL, lw=0.6, zorder=3)   # no pointwise floor: curves may cross it
    bx.plot(phi, sig * u, color=INK, lw=0.8, zorder=4)
    q_phi = (math.degrees(math.atan2(qh[1], qh[0])) - major_deg) % 180.0
    bx.axvline(q_phi, color=RULE, lw=0.5, zorder=0)
    ymax_b = 3.2
    bx.set_xlim(0, 180)
    bx.set_ylim(0, ymax_b)
    bx.set_xticks([0, 90, 180])
    bx.set_xticklabels([r"$0^\circ$", r"$90^\circ$", r"$180^\circ$"])
    bx.set_yticks([0, 1, 2, 3])
    bx.set_xlabel(r"angle of $q$ from major axis")
    bx.set_ylabel(r"$h(q)$ $\big/$ r.m.s.\ spread")
    panel_tag(bx, "b", r"every direction")
    bx.text(90, 0.17, r"$\sigma_C(q)$", fontsize=FS_NOTE, ha="center", va="center")
    assert (h_m1 < h_m0).any() and h_m1.min() < floor     # the floor is not pointwise in q
    bx.annotate(r"$q$ of (a)", xy=(q_phi, ymax_b), xytext=(2.5, -1.5), textcoords="offset points",
                fontsize=FS_NOTE, color=GRAY, ha="left", va="top")

    # --- (c) ledger: root mean square over directions ----------------------------
    cx.set_xlim(0, 1)
    cx.set_ylim(0, ymax_b)
    cx.axis("off")
    x0, x1 = 0.035, 0.145
    cx.add_patch(Rectangle((x0, 0.0), x1 - x0, floor * u, fc=tint(TEAL, 0.20), ec="none",
                           zorder=1))
    marks = [(levels["ball"] * u, GRAY, r"ball"),
             (levels["box"] * u, CRIMSON, r"box"),
             (levels["mahal"] * u, PLUM, r"$\Sigma_C$"),
             (levels["sqrt"] * u, COBALT, r"$\Sigma_C^{1/2}$")]
    marks.sort(key=lambda t: -t[0])
    lab_y = [t[0] for t in marks]
    gap = 0.335
    lab_y[0] += 0.39
    for i in range(1, len(lab_y)):                      # push labels apart, top to bottom
        lab_y[i] = min(lab_y[i], lab_y[i - 1] - gap)
    for (y, col, lab), ly in zip(marks, lab_y):
        cx.plot([x0, x1], [y, y], color=col, lw=1.1, zorder=3, solid_capstyle="butt")
        cx.plot([x1 + 0.02, 0.25, 0.29], [y, ly, ly], color=col, lw=0.4, zorder=2)
        cx.text(0.31, ly, lab, color=col, fontsize=FS_NOTE, ha="left", va="center")
        cx.text(0.99, ly, rf"${y:.2f}$", color=col, fontsize=FS_NOTE, ha="right", va="center")
    cx.plot([x0, x1], [floor * u, floor * u], color=TEAL, lw=1.1, zorder=3, solid_capstyle="butt")
    cx.plot([x0, x1], [1.0, 1.0], color=INK, lw=1.1, zorder=3, solid_capstyle="butt")
    cx.text(0.20, floor * u + 0.035, r"$\sqrt{r_{\mathrm{eff}}}$", color=TEAL, fontsize=FS_NOTE,
            ha="left", va="center")
    cx.text(0.99, floor * u + 0.035, rf"${floor * u:.2f}$", color=TEAL, fontsize=FS_NOTE,
            ha="right", va="center")
    cx.text(0.20, 0.965, r"spread", color=INK, fontsize=FS_NOTE, ha="left", va="center")
    cx.text(0.99, 0.965, r"$1$", color=INK, fontsize=FS_NOTE, ha="right", va="center")
    cx.text(0.20, 0.50, r"\textit{no enclosing}", color=TEAL, fontsize=FS_NOTE, ha="left",
            va="center")
    cx.text(0.20, 0.29, r"\textit{ellipsoid}", color=TEAL, fontsize=FS_NOTE, ha="left",
            va="center")
    panel_tag(cx, "c", r"r.m.s.\ over $q$", dx=1)
    save(fig, "fig2_schatten_floor")


# ----------------------------------------------------------------------------
# F3  Bennett-Chebyshev bracket: two parabolas, two chords
# ----------------------------------------------------------------------------
def _bennett_excess(a, s2):
    """e^{B(a)} - 1 for the two-point law on {a, -s2/a}; stable for small arguments."""
    p = s2 / (a * a + s2)
    return p * np.expm1(a) + (1.0 - p) * np.expm1(-s2 / a)


def fig_bennett():
    """X in [l, u], E X = 0, Var X = s2.  The quadratic Q+ touching e^x at x- = -s2/u and
    meeting it at u dominates e^x on [l, u]; Q- touching at x+ = -s2/l and meeting it at l
    is dominated.  Their means depend on two moments only and equal the chord values at 0.
    """
    lo, up, s2 = -2.0, 1.6, 1.0
    xm, xp = -s2 / up, -s2 / lo
    assert lo <= xm < 0 < xp <= up and s2 <= -lo * up

    def quad(touch, meet):
        c = (math.exp(meet) - math.exp(touch) * (1 + meet - touch)) / (meet - touch)**2
        return lambda x: math.exp(touch) * (1 + (x - touch)) + c * (x - touch)**2

    Qp, Qm = quad(xm, up), quad(xp, lo)
    Mp, Mm = 1 + _bennett_excess(up, s2), 1 + _bennett_excess(lo, s2)
    pu, pl = s2 / (up**2 + s2), s2 / (lo**2 + s2)       # masses of the atoms at u and at l
    xs = np.linspace(lo, up, 4001)
    assert np.all(Qp(xs) - np.exp(xs) > -1e-12) and np.all(np.exp(xs) - Qm(xs) > -1e-12)
    # chord through the two atoms, read at the mean 0, equals the two-point expectation
    chord = lambda x0, x1: (math.exp(x0) * x1 - math.exp(x1) * x0) / (x1 - x0)
    assert math.isclose(chord(xm, up), Mp) and math.isclose(chord(lo, xp), Mm)
    assert 1.0 < Mm < Mp
    # the mean of Q+ under any law with these two moments is e^{kappa+}
    c_p = (math.exp(up) - math.exp(xm) * (1 + up - xm)) / (up - xm)**2
    assert math.isclose(math.exp(xm) * (1 - xm) + c_p * (s2 + xm**2), Mp)

    fig = new_figure(2.72)
    ax = axes_in(fig, 0.36, 0.44, 3.52, 2.00)
    bx = axes_in(fig, 4.58, 0.44, 1.60, 2.00)

    # --- (a) the sandwich -----------------------------------------------------
    x_all = np.linspace(lo - 0.32, up + 0.2, 500)
    ax.fill_between(xs, np.exp(xs), Qp(xs), color=tint(CRIMSON, 0.13), lw=0, zorder=1)
    ax.fill_between(xs, Qm(xs), np.exp(xs), color=tint(TEAL, 0.15), lw=0, zorder=1)
    xq = np.linspace(lo - 0.32, up, 400)
    ax.plot(xq, Qp(xq), color=CRIMSON, lw=0.7, zorder=3)
    xq = np.linspace(lo, up + 0.2, 400)
    ax.plot(xq, Qm(xq), color=TEAL, lw=0.7, zorder=3)
    ax.plot([xm, up], [math.exp(xm), math.exp(up)], color=CRIMSON, lw=0.8, ls=DASH, zorder=4)
    ax.plot([lo, xp], [math.exp(lo), math.exp(xp)], color=TEAL, lw=0.8, ls=DASH, zorder=4)
    ax.plot(x_all, np.exp(x_all), color=INK, lw=1.3, zorder=5)
    for x0 in (lo, xm, xp, up):
        ax.plot([x0, x0], [0, math.exp(x0)], color=RULE, lw=0.5, zorder=0)
    ax.plot([0, 0], [0, Mp], color=RULE, lw=0.5, zorder=0)
    # atoms, area proportional to probability
    k_area = 62.0
    ax.scatter([xm, up], [math.exp(xm), math.exp(up)], s=[k_area * (1 - pu), k_area * pu],
               color=CRIMSON, zorder=7, lw=0.5, edgecolor="white")
    ax.scatter([lo, xp], [math.exp(lo), math.exp(xp)], s=[k_area * pl, k_area * (1 - pl)],
               color=TEAL, zorder=7, lw=0.5, edgecolor="white")
    # the bracket at the mean
    ax.plot([0, 0], [Mm, Mp], color=PLUM, lw=2.0, zorder=8, solid_capstyle="butt")
    for y0 in (Mm, Mp):
        ax.plot([-0.045, 0.045], [y0, y0], color=PLUM, lw=0.9, zorder=8, solid_capstyle="butt")
    ax.plot([0], [1.0], marker="o", ms=2.6, color=INK, zorder=8)

    ax.set_xlim(lo - 0.32, up + 0.2)
    ax.set_ylim(0, 5.45)
    ax.set_xticks([lo, xm, 0, xp, up])
    ax.set_xticklabels([r"$\ell_c$", r"$-\sigma^2/u_c$", r"$0$", r"$-\sigma^2/\ell_c$", r"$u_c$"])
    ax.set_yticks([0, 1, 2, 3, 4, 5])
    ax.set_xlabel(r"centred score $x$")
    panel_tag(ax, "a", r"$Q_-\le e^x\le Q_+$ on $[\ell_c,u_c]$; chords read at the mean")

    ax.text(1.715, 5.22, r"$e^x$", fontsize=FS_NOTE, ha="left", va="center")
    ax.text(-1.97, 1.20, r"$Q_+$", color=CRIMSON, fontsize=FS_NOTE, ha="left", va="bottom")
    ax.text(1.835, Qm(1.8), r"$Q_-$", color=TEAL, fontsize=FS_NOTE, ha="left", va="center")
    ax.text(-1.02, 3.02, r"$e^{B(\ell_c)}\le\ e^{\kappa_C}\le\ e^{B(u_c)}$", color=PLUM,
            fontsize=FS_TAG, ha="center", va="bottom")
    leader(ax, (-0.72, 2.93), (-0.035, Mp + 0.03), color=PLUM)
    on_chord = lambda x0, x1, x: math.exp(x0) + (math.exp(x1) - math.exp(x0)) * (x - x0) / (x1 - x0)
    ax.text(0.86, on_chord(xm, up, 0.86) + 0.07, r"upper law", color=CRIMSON, fontsize=FS_NOTE,
            ha="right", va="bottom", rotation_mode="anchor",
            rotation=page_angle(ax, (xm, math.exp(xm)), (up, math.exp(up))))
    ax.text(-0.75, on_chord(lo, xp, -0.75) + 0.07, r"lower law", color=TEAL, fontsize=FS_NOTE,
            ha="center", va="bottom", rotation_mode="anchor",
            rotation=page_angle(ax, (lo, math.exp(lo)), (xp, math.exp(xp))))

    # --- (b) width against scale ----------------------------------------------
    t = np.geomspace(0.02, 2.6, 300)
    delta = t * (up - lo)
    width = (np.log1p(_bennett_excess(t * up, t * t * s2))
             - np.log1p(_bennett_excess(t * lo, t * t * s2)))
    cubic = (t * t * s2) * delta / 6.0 * (1.0 - s2 / abs(lo * up))
    hoeff = delta**2 / 8.0
    small = t < 0.06
    assert np.allclose(width[small], cubic[small], rtol=0.03)
    assert np.all(width < hoeff)
    bx.loglog(delta, hoeff, color=GRAY, lw=0.9, zorder=2)
    bx.loglog(delta, cubic, color=PLUM, lw=0.7, ls=DASH, zorder=3)
    bx.loglog(delta, width, color=PLUM, lw=1.3, zorder=4)
    w1 = math.log(Mp) - math.log(Mm)
    bx.plot([up - lo], [w1], marker="o", ms=3.4, mfc="white", mec=INK, mew=0.7, zorder=6)
    bx.set_xlim(delta[0], delta[-1])
    bx.set_ylim(2e-6, 20)
    bx.set_xlabel(r"range $\Delta=u_c-\ell_c$")
    bx.set_yticks([1e-5, 1e-3, 1e-1, 1e1])
    bx.minorticks_off()
    bx.set_xticks([0.1, 1, 10][:2])
    panel_tag(bx, "b", r"width $B(u_c)-B(\ell_c)$")
    bx.text(0.115, 1.5 * 0.115**2 / 8, r"$\Delta^2/8$", color=GRAY, fontsize=FS_NOTE, ha="left",
            va="bottom", rotation=page_angle(bx, (0.1, 0.1**2 / 8), (1.0, 1 / 8)),
            rotation_mode="anchor")
    bx.text(8.6, 6.5e-6, r"$\dfrac{\sigma^2\Delta}{6}\Bigl(1-\dfrac{\sigma^2}{|\ell_cu_c|}\Bigr)$",
            color=PLUM, fontsize=FS_NOTE, ha="right", va="bottom")
    # slope marks: a run of one decade is too long here, so use a factor 2.2
    for x0, k, col, lab_dx in ((0.105, 3, PLUM, 1.13),):
        x1 = x0 * 2.2
        y0 = 0.82 * (x0 / (up - lo))**3 * s2 * (up - lo) / 6.0 * (1.0 - s2 / abs(lo * up))
        bx.plot([x0, x1, x1], [y0, y0, y0 * (x1 / x0)**k], color=col, lw=0.5, zorder=3)
        bx.text(x1 * lab_dx, y0 * (x1 / x0)**(k / 2), rf"${k}$", color=col, fontsize=FS_NOTE,
                ha="left", va="center")
    print(f"    bennett: e^k- = {Mm:.4f}, e^k+ = {Mp:.4f}, width = {w1:.4f}, "
          f"cubic term = {s2 * (up - lo) / 6 * (1 - s2 / abs(lo * up)):.4f}, "
          f"Hoeffding = {(up - lo)**2 / 8:.3f}")
    save(fig, "fig3_bennett_bracket")





def signed_point(ax, x, y, sign, size=9.5):
    """Value sign, redundant in hue and glyph for monochrome print."""
    col = CRIMSON if sign > 0 else COBALT
    ax.plot(x, y, marker="o", ms=size, mfc=tint(col, .12), mec=col, mew=.7,
            zorder=5, clip_on=False)
    ax.plot(x, y, marker="+" if sign > 0 else "_", ms=size*.56, mew=.85, mec=col,
            zorder=6, clip_on=False)


def fig_support():
    """Same radius, mean, key covariance and first mixed moment, different outputs."""
    fig = new_figure(2.22)
    for i, (name, shift) in enumerate([(r"axis pairs", 0.), (r"cube", math.pi/4)]):
        ax = axes_in(fig, .025 + i*1.85, .365, 1.68, 1.59)
        ax.set(xlim=(-1.23, 1.23), ylim=(-1.16, 1.16))
        ax.set_aspect("equal")
        ax.axis("off")
        angles = shift+np.arange(4)*math.pi/2
        keys = np.column_stack([np.cos(angles), np.sin(angles)])
        signs = np.array([1, -1, 1, -1])
        assert np.allclose(keys.T@keys/4, np.eye(2)/2)
        assert np.allclose(keys.mean(0), 0) and np.allclose(signs@keys, 0)
        ax.add_patch(Circle((0, 0), 1, ec=RULE, lw=.65, fc=tint(COBALT,.027)))
        ax.add_patch(Polygon(keys, closed=True, fill=False, ec=GRAY, ls=DASH, lw=.65))
        ax.axhline(0, lw=.4, color=RULE)
        ax.axvline(0, lw=.4, color=RULE)
        vec(ax, (0, 0), (.60, 0), color=INK, head=5)
        ax.text(.33, .08, r"$q$", ha="center", va="bottom")
        for (x, y), s in zip(keys, signs):
            signed_point(ax, x, y, s, 11)
        if i:
            for x in [-1/math.sqrt(2), 1/math.sqrt(2)]:
                ax.plot([x,x],[-.78,.78],color=TEAL,lw=.8,zorder=3)
        panel_tag(ax, "ab"[i], name)
        formula = r"$O/M_V=\tanh^2(\theta/2)$" if i == 0 else r"$O/M_V=0$"
        ax.text(.5,-.120,formula,ha="center",va="center",transform=ax.transAxes,
                color=CRIMSON if not i else TEAL,fontsize=FS_TAG)
        for t in np.linspace(0, 10, 31):
            w = np.exp(t*keys[:,0])
            assert np.isclose(w@signs/w.sum(), np.tanh(t/2)**2 if not i else 0.)
    ax = axes_in(fig,4.13,.40,2.07,1.53)
    ax.set(xlim=(0,10), ylim=(-.04,1.07), xticks=[0,2,4,6,8,10],yticks=[0,.5,1])
    ax.set_yticklabels([r"$0$",r"$1/2$",r"$1$"])
    ax.spines["left"].set_bounds(0,1)
    ax.set_xlabel(r"score radius $\theta=\|q\|_2\,\rho$",labelpad=2)
    ax.axhline(.5, color=RULE, ls=DOT,lw=.7)
    ts = np.linspace(0,10,501)
    for d, c, tx, ty in [(2, CRIMSON, 1.24, .86),(16, PLUM, 4.86,.59),
                          (128, COBALT, 7.65,.34)]:
        y = np.cosh(ts)-1
        ax.plot(ts,y/(d+y),color=c,lw=1.15)
        cut = np.arccosh(1+d)
        ax.plot(cut,.5,"o",mfc="white",mec=c,ms=3.5,mew=.75)
        angle = page_angle(ax, (4, .3), (5.5, .68)) if d == 16 else 0
        ax.text(tx,ty,rf"$d={d}$",color=c,fontsize=FS_NOTE,ha="center",va="center",
                rotation=angle, bbox=dict(fc="white", ec="none", pad=.45))
    ax.axhline(0,color=TEAL,lw=1.1)
    ax.text(8.7,.07,r"cube",color=TEAL,fontsize=FS_NOTE,ha="center")
    panel_tag(ax,"c",r"output along the first axis")
    save(fig,"fig1_support")


def fig_tree():
    """Two moment cancellations and the resulting dimension-free threshold."""
    fig = new_figure(2.47)
    ax = axes_in(fig,.33,.49,1.66,1.60)
    ax.set(xlim=(-1,1),ylim=(-1.25,1.28))
    ax.set_xticks([-1,0,1])
    ax.set_yticks([-1,0,1])
    ax.set_yticklabels([r"$-1$",r"$0$",r"$1$"])
    ax.set_xlabel(r"local coordinate $Y_1$")
    for j in range(4):
        l = j/2-1
        xs = np.linspace(l,l+.5,101)
        z = (1,-1,-1,1)[j]
        c = CRIMSON if z>0 else COBALT
        win = z*np.sin((xs-l)*2*math.pi)
        ax.fill_between(xs,0,win,color=tint(c,.14),lw=0)
        ax.plot(xs,win,color=c,lw=1.1)
        ax.plot([xs[0],xs[-1]],[z,z],color=c,lw=.85,ls=DASH)
        if j:
            ax.axvline(l,color=RULE,ls=DOT,lw=.5,zorder=0)
    ax.axhline(0,color=GRAY,lw=.55)
    z = (np.arange(32)*2+1)/32-1
    for y in (np.repeat([1,-1,-1,1],8), np.repeat([1,-1,-1,1],8)*np.abs(np.sin(z*2*math.pi))):
        assert np.allclose([y.sum(),y@z],0)
    panel_tag(ax,"a",r"two hidden signs")
    bx = axes_in(fig,2.27,.49,1.65,1.60)
    bx.axis("off")
    bx.set(xlim=(-1.1,1.1),ylim=(-1.1,1.1))
    bx.set_aspect("equal")
    for sx in [-1,1]:
        for sy in [-1,1]:
            col = CRIMSON if sx*sy>0 else COBALT
            bx.add_patch(Rectangle((min(0,sx),min(0,sy)),1,1,
                                    fc=tint(col,.065),ec=RULE,lw=.6))
            for offx in [-.25,.25]:
                for offy in [-.25,.25]:
                    x, y = .5*sx+offx,.5*sy+offy
                    signed_point(bx, x,y,sx*sy,8.25)
    for x in (-.75,.25):
        for y in (-.75,.25):
            bx.add_patch(Circle((x,y),.126,fc="none",ec=PLUM,lw=.8,zorder=4))
    vec(bx, (.36,.36),(.656,.656),head=5.0)
    bx.text(.44,.65,r"$q$",fontsize=FS_TAG)
    bx.text(.5,-.105,r"one quartet",transform=bx.transAxes,ha="center",color=PLUM)
    panel_tag(bx,"b",r"four related rows")
    cx = axes_in(fig,4.50,.49,1.70,1.60)
    u = np.geomspace(.08,4.,250)
    lo = np.tanh(u/(2*np.sqrt(2)))**2
    hi = 1 - np.exp(-(1-4**-2)*u*u/6.)
    assert np.all(lo<=hi)
    cx.fill_between(u,lo,hi,color=tint(PLUM,.18),lw=0)
    cx.plot(u,hi,color=COBALT,lw=1.15)
    cx.plot(u,lo,color=TEAL,lw=1.15)
    cx.set_xscale("log")
    cx.set_yscale("log")
    cx.set(xlim=(.08,4.2),ylim=(.0005,1.35))
    cx.set_xticks([.1,.25,1,4])
    cx.set_xticklabels([r"$0.1$",r"$0.25$",r"$1$",r"$4$"])
    cx.set_yticks([.001,.01,.1,1])
    cx.minorticks_off()
    cx.set_xlabel(r"leaf scale $u=\beta a/g$")
    cx.text(.30,.18,r"upper",color=COBALT,ha="center",fontsize=FS_NOTE)
    cx.text(1.7,.018,r"lower",color=TEAL,ha="center",fontsize=FS_NOTE)
    leader(cx, (.31, .155), (.51, -math.expm1(-(1-4**-2)*.51**2/6)), color=COBALT)
    leader(cx, (1.64, .030), (1.35, math.tanh(1.35/(2*math.sqrt(2)))**2), color=TEAL)
    cx.plot([.35,.7,.7],[.005,.005,.02],color=PLUM,lw=.55)
    cx.text(.775,.009,r"$2$",color=PLUM,fontsize=FS_NOTE,va="center")
    panel_tag(cx,"c",r"zero-read error $/M_V$",dx=-8)
    save(fig,"fig5_tree")


def fig_recovery():
    """A feasible affine approximation and a dual witness with the same objective."""
    fig = new_figure(2.48)
    x = np.arange(-5,6)/4
    x = x[x!=0]
    m = np.median(abs(x))
    secant = lambda z: np.cosh(m) + np.sinh(m)/m*z
    w = np.sign(abs(x)-m)
    p = np.exp(x)
    gap = abs(p-secant(x)).sum()/p.sum()
    assert np.allclose([w.sum(),w@x],0) and np.isclose(gap,w@p/p.sum())

    ax = axes_in(fig,.25,.48,1.73,1.63)
    z = np.linspace(-1.4,1.4,601)
    ax.set(xlim=(-1.4,1.4),ylim=(-.35,4.25),xticks=[-m,0,m],yticks=[0,1,2,3,4])
    ax.set_xticklabels([r"$-m$",r"$0$",r"$m$"])
    ax.set_xlabel(r"centred score $x$")
    ax.axhline(0,color=RULE,lw=.45)
    for i in [-m,m]:
        ax.plot([i,i],[-.35,math.exp(i)],ls=DOT,color=GRAY,lw=.65)
    for sign,col in [(1,CRIMSON),(-1,COBALT)]:
        ax.fill_between(z,secant(z),np.exp(z),where=sign*(abs(z)-m)>=0,
                        interpolate=True,color=tint(col,.22),lw=0)
    ax.plot(z,np.exp(z),color=INK,lw=1.05)
    ax.plot(z,secant(z),color=PLUM,lw=.95,ls=DASH)
    ax.plot([-m,m],np.exp([-m,m]),"o",ms=3.6,mec=PLUM,mfc="white",mew=.75)
    ax.text(.76,3.58,r"$e^x$",fontsize=FS_TAG)
    ax.text(1.07,1.37,r"$L_m(x)$",color=PLUM,fontsize=FS_NOTE,ha="center")
    panel_tag(ax,"a","two contacts")

    bx = axes_in(fig,2.42,.48,1.60,1.63)
    bx.set(xlim=(-1.5,1.5),ylim=(-1.35,1.38),xticks=[-m,0,m],yticks=[-1,0,1])
    bx.set_xticklabels([r"$-m$",r"$0$",r"$m$"])
    bx.set_yticklabels([r"$-1$",r"$0$",r"$1$"])
    bx.set_xlabel(r"centred score $x$")
    bx.axhline(0,color=GRAY,lw=.5)
    for i in (-m,m):
        bx.axvline(i,color=RULE,lw=.55,ls=DOT)
    for i,j in zip(x,w):
        if j:
            col = CRIMSON if j>0 else COBALT
            bx.plot([i,i],[0,j],color=col,lw=.7)
            signed_point(bx,i,j,j,7.3)
        else:
            bx.plot(i,0,"o",ms=4.5,mfc="white",mec=PLUM,mew=.8)
    bx.text(0,.61,r"$\mathbb{E}w=0$",ha="center",fontsize=FS_NOTE)
    bx.text(0,.28,r"$\mathbb{E}[Xw]=0$",ha="center",fontsize=FS_NOTE)
    panel_tag(bx,"b",r"even witness $w$")

    cx = axes_in(fig,4.60,.48,1.59,1.63)
    r = np.linspace(0,1.25,501)
    y = abs(np.cosh(x[:,None])-np.cosh(r)).sum(axis=0)/p.sum()
    assert np.isclose(y.min(),gap) and np.isclose(r[y.argmin()],m)
    cx.set(xlim=(0,1.28),ylim=(.165,.39),yticks=[.2,.25,.30,.35],xticks=[0,.5,m,1.25])
    cx.set_xticklabels([r"$0$",r"$1/2$",r"$m$",r"$5/4$"])
    cx.set_xlabel(r"threshold $t$")
    cx.axhline(gap,color=PLUM,lw=.75,ls=DASH)
    cx.plot(r,y,color=TEAL,lw=1.1)
    cx.plot(m,gap,"o",mec=PLUM,mfc="white",ms=4,mew=.8)
    cx.text(.19,.335,r"secant loss",fontsize=FS_NOTE,color=TEAL)
    leader(cx,(.45,.324),(.285,.246),TEAL)
    cx.text(.045,.195,r"dual value",fontsize=FS_NOTE,color=PLUM)
    panel_tag(cx,"c",r"matching bounds",dx=-7)
    save(fig,"fig4_recovery")

def fig_transcript():
    """An adaptive transcript preserved by reversing the undetected cells."""
    fig = new_figure(2.98)
    n = 16
    key = (2*np.arange(n)+1-n)/n
    base = np.tile([1,-1,-1,1],4)
    alt = base*np.repeat([1,-1,1,-1],4)
    probs = np.exp(2*key)
    probs /= probs.sum()
    pi = probs.reshape(4,4).sum(axis=1)
    unread = pi[1::2].sum()
    H = np.tanh(.5/2)*np.tanh(.5/4)
    for I in [slice(8,16),slice(2,4),slice(10,11)]:
        for offset in (np.ones(n), key):
            assert np.isclose(base[I]@offset[I],alt[I]@offset[I])
    assert np.isclose(probs@(base-alt),2*H*unread)

    ax = axes_in(fig,.09,1.42,4.0,1.16)
    ax.set(xlim=(-.25,16.25),ylim=(-.46,4.36))
    ax.axis("off")
    for j in range(4):
        ax.add_patch(Rectangle((4*j,-.34),4,2.68,ec=RULE,lw=.5,ls=DASH,
                               fc=tint(PLUM,.057) if j%2 else tint(TEAL,.068)))
    for depth in range(5):
        width = 16/2**depth
        for j in range(2**depth):
            x,y = (j+.5)*width,4-depth
            if depth<4:
                for delta in (-.25,.25):
                    ax.plot([x,x+delta*width],[y,y-1],lw=.58,color=GRAY,zorder=1)
            ax.plot(x,y,"o",ms=4.5 if depth<4 else 3.6,mec=GRAY,mfc="white",mew=.60)
    for i,(x,y) in enumerate([(12.,3.),(3.,1.),(10.5,0.)],1):
        col = COBALT if i==1 else TEAL
        ax.plot(x,y,"o",ms=11,mec=col,mfc=col,zorder=4)
        ax.text(x,y,str(i),ha="center",va="center",fontsize=FS_NOTE,
                color="white",zorder=5)
    ax.text(15.95,3.98,"coarse probe",fontsize=FS_NOTE,color=COBALT,va="center",ha="right")
    leader(ax,(13.54,3.69),(12.27,3.22),COBALT)
    panel_tag(ax,"a","three probes",dy=6)

    bx = axes_in(fig,.09,.135,4.0,.91)
    bx.set(xlim=(-.25,16.25),ylim=(-.4,2.05))
    bx.axis("off")
    for j in range(4):
        col = PLUM if j%2 else TEAL
        bx.add_patch(Rectangle((4*j,-.33),4,1.65,fc=tint(col,.061),ec=RULE,lw=.5))
        label = "flipped" if j%2 else "fixed"
        bx.text(4*j+2,1.57,rf"$C_{j+1}$ {label}",ha="center",fontsize=FS_NOTE,color=col)
    for i in range(n):
        signed_point(bx,i+.5,.91,base[i],8.0)
        signed_point(bx,i+.5,.085,alt[i],8.0)
    panel_tag(bx,"b","two inputs, identical replies",dy=4)

    cx = axes_in(fig,4.62,.46,1.59,2.12)
    cx.set(xlim=(.45,4.55),ylim=(0,.91),xticks=range(1,5),yticks=[0,.2,.4,.6,.8])
    cx.set_xticklabels([rf"$C_{i}$" for i in range(1,5)])
    cx.set_xlabel("cell")
    for i,p in enumerate(pi):
        col = PLUM if i%2 else TEAL
        cx.bar(i+1,p,width=.64,color=tint(col,.24),edgecolor=col,lw=.8)
        cx.text(i+1,p+.027,f"{p:.2f}",ha="center",fontsize=FS_NOTE,color=col)
    cx.text(.68,.804,rf"$\pi_2+\pi_4={unread:.3f}$",color=PLUM,fontsize=FS_NOTE)
    cx.axhline(.5,ls=DOT,color=GRAY,lw=.5,zorder=0)
    panel_tag(cx,"c",r"attention mass $\pi_i$",dx=-10,dy=6)
    save(fig,"fig6_transcript")

def fig_resolution():
    """The fixed-direction risk and the uniform no-read tests are different objects."""
    fig = new_figure(2.73)
    ax = axes_in(fig,.65,.47,2.40,1.90)
    grid = np.arange(-3,4,2)/4
    y = np.array(np.meshgrid(grid,grid)).reshape(2,-1).T

    def risk(direction):
        c = np.cosh(y@direction)
        return np.abs(c-np.median(c,axis=0)).sum(axis=0)/c.sum(axis=0)

    angle = np.linspace(0,45,1001)
    t = np.radians(angle)
    a, b = np.cos(t), np.sin(t)
    values = risk(np.array([a,b]))
    limit = np.maximum(a*a/8,(a*a+3*a*b)/16)
    slope = (np.sqrt(10)-1)/3
    peak = np.degrees(np.arctan(slope))
    sharp = (1+np.sqrt(10))/32
    assert np.isclose(limit.max(),sharp) and abs(angle[limit.argmax()]-peak)<.03
    off = risk(np.array([.8,.6]))
    diag = math.tanh(1/(2*math.sqrt(2)))**2
    assert np.isclose(values[-1],diag) and off>diag
    ax.set(xlim=(0,45.5),ylim=(.100,.1345),xticks=[0,15,30,45],
           yticks=[.10,.11,.12,.13])
    ax.set_xticklabels(["$"+str(i)+r"^\circ$" for i in [0,15,30,45]])
    ax.set_xlabel(r"angle to the first axis")
    ax.set_ylabel(r"error $/(M_V u^2)$",labelpad=2)
    ax.plot(angle,limit,color=COBALT,ls=DASH,lw=.98)
    ax.plot(peak,sharp,"o",ms=3.8,mec=COBALT,mfc="white",mew=.80)
    ax.text(3,.129,r"$u\to 0$",fontsize=FS_NOTE,color=COBALT)
    ax.text(3.5,.107,r"$u=1$",fontsize=FS_NOTE,color=INK)
    ax.plot(angle,values,color=INK,lw=1.15)
    x = np.degrees(np.arctan(.75))
    ax.plot(x,off,"o",ms=4.2,mec=PLUM,mfc="white",mew=.88)
    ax.plot(45,diag,"o",ms=4.2,mec=TEAL,mfc="white",mew=.88,clip_on=False)
    ax.text(30,.111,r"$(4/5,3/5)$",color=PLUM,ha="center",fontsize=FS_NOTE)
    leader(ax,(32,.114),(x-.13,off-.0007),PLUM)
    ax.text(43,.104,r"diagonal",color=TEAL,fontsize=FS_NOTE,ha="right")
    leader(ax,(42,.1068),(44.8,diag-.00065),TEAL)
    panel_tag(ax,"a",r"directional error, $a=4$",dx=-17)

    bx = axes_in(fig,3.86,.47,2.31,1.90)
    ticks = [2**i for i in range(7)]
    bx.set(xlim=(-.5,6.5),ylim=(-.5,6.5),xticks=range(7),yticks=range(7))
    bx.set_xticklabels([str(i) for i in ticks])
    bx.set_yticklabels([str(2*i) for i in ticks])
    bx.set_xlabel(r"score scale $\beta$")
    bx.set_ylabel(r"points per axis $a$",labelpad=3)
    states = {}
    for i,beta in enumerate(ticks):
        for j,a in enumerate(2*v for v in ticks):
            u = beta*a/256
            lo = math.tanh(u/(2*math.sqrt(2)))**2
            hi = -math.expm1(-(1-a**-2)*u**2/6)
            median = -math.expm1(-(1/8+(1-4/a**2)/48)*u**2)
            assert lo<=median+1.e-14 and median<=hi+1.e-14
            if hi<=.01:
                mark,col = "+",TEAL
            elif median<=.01:
                mark,col = "M",PLUM
            else:
                assert lo>.01
                mark,col = "-",CRIMSON
            states[beta,a] = mark
            bx.add_patch(Rectangle((i-.5,j-.5),1,1,fc=tint(col,.13),ec="white",lw=.85))
            bx.text(i,j,"$"+mark+"$",va="center",ha="center",color=col,fontsize=FS_TAG)
            if (beta,a) in [(1,64),(16,4)]:
                bx.add_patch(Rectangle((i-.47,j-.47),.94,.94,fill=False,ec=INK,lw=.7))
    assert states[1,32]==states[16,4]=="+" and states[16,8]=="-"
    assert {ij for ij,value in states.items() if value=="M"}=={(1,64),(2,32),(4,16),(8,8)}
    panel_tag(bx,"b",r"zero reads, $\varepsilon/M_V=0.01$",dx=-13)
    save(fig,"fig7_resolution")


def fig_sampling():
    """Probe exponents and RMS bounds for the joint residual estimator."""
    fig = new_figure(2.79)
    ax = axes_in(fig,.52,.48,2.37,1.94)
    x = np.linspace(0,6,601)
    ax.set(xlim=(0,6.12),ylim=(0,6.32),xticks=range(7),yticks=range(7))
    ax.set_xlabel(r"ratio $d/p$")
    ax.set_ylabel(r"exponent of $1/\varepsilon$")
    ax.plot(x,x,color=INK,lw=1.2)
    ax.plot(x,2*x/(2+x),color=TEAL,lw=1.3)
    ax.axhline(2,color=COBALT,ls=DASH,lw=1.)
    ax.plot([4,4,np.nan,4,4],[4/3,2.12,np.nan,2.61,4],color=GRAY,lw=.65,ls=DOT,zorder=0)
    for y,col in [(4,INK),(4/3,TEAL)]:
        ax.plot(4,y,"o",ms=4,mew=.85,mec=col,mfc="white")
    ax.text(1.4,3.1,r"deterministic",color=INK,fontsize=FS_NOTE,
            rotation=page_angle(ax,(0,0),(6,6)))
    ax.text(3.0,2.27,r"direct sampling",color=COBALT,fontsize=FS_NOTE)
    ax.text(2.6,.38,r"residual sampling",color=TEAL,fontsize=FS_NOTE)
    ax.text(4.24,3.61,r"$4$",color=INK,fontsize=FS_NOTE)
    ax.text(4.2,.94,r"$4/3$",color=TEAL,fontsize=FS_NOTE)
    panel_tag(ax,"a","probe complexity",dx=-12)

    # The axial query and both values depend only on the first coordinate.
    # The second coordinate sums out, but the number of summaries is 4**t.
    g = 256
    i = np.arange(g)
    x = (2*i+1-g)/g
    v = (-1.)**i
    p = np.exp(x)/np.exp(x).sum()
    assert np.isclose(p@v,-np.tanh(1/g))

    def variance(w,y):
        return w@((y-w@y)**2)

    data = []
    for t in range(7):
        N = 4**t
        cells = x.reshape(2**t,-1)
        X = (cells-cells.mean(axis=1,keepdims=True)).ravel()
        weights = np.exp(x-X)
        weights /= weights.sum()
        delta1 = np.expm1(X)-X
        delta2 = delta1-X**2/2
        assert np.allclose(v.reshape(2**t,-1).mean(1),0.)
        def rms_bound(y):
            return math.sqrt(2*(variance(weights,y)+variance(weights,delta2))/N)
        data.append((2*N, math.sqrt(variance(p,v)/(2*N)), rms_bound(delta1*v),
                     rms_bound(delta1*X+delta2*(x-X))))
    budget,raw,rough,smooth = np.array(data).T
    assert np.all(smooth<rough) and np.all(rough<raw)

    bx = axes_in(fig,3.78,.48,2.36,1.94)
    bx.set_xscale("log",base=2)
    bx.set_yscale("log")
    bx.set(xlim=(1.4,12000),ylim=(2e-9,2.8),
           xticks=budget[::2],yticks=[1e-8,1e-6,1e-4,1e-2,1.])
    bx.minorticks_off()
    bx.set_xticklabels([str(int(b)) for b in budget[::2]])
    bx.set_xlabel(r"total probes $2N$")
    bx.set_ylabel(r"r.m.s.\ error or bound",labelpad=2)
    for y,col,mark,ls in [(raw,COBALT,"o",DASH),(rough,TEAL,"s","-"),(smooth,PLUM,"^","-")]:
        bx.plot(budget,y,ls=ls,lw=.98,color=col,marker=mark,ms=3.9,
                mfc="white",mec=col,mew=.82)
    bx.text(80,.35,r"direct, alternating",fontsize=FS_NOTE,color=COBALT)
    bx.text(140,2.1e-3,r"residual, alternating",fontsize=FS_NOTE,color=TEAL)
    leader(bx,(1150,1.4e-3),(2048,1.1e-5),TEAL)
    bx.text(3,2e-6,r"residual, linear",fontsize=FS_NOTE,color=PLUM)
    leader(bx,(36,5.7e-6),(92,6.3e-5),PLUM)
    panel_tag(bx,"b",r"equal budgets, $d=2$, $r=1$",dx=-16)
    save(fig,"fig8_sampling")

def fig_prices():
    """Group windows and the rate in row units, omitting multiplicative constants."""
    fig = new_figure(2.93)
    ax = axes_in(fig,.35,.53,2.35,1.96)
    ax.set(xlim=(-1,1),ylim=(-1.46,1.47),xticks=[-1,-.5,0,.5,1],yticks=[-1,0,1])
    ax.set_xlabel(r"local coordinate $Y_1$")
    ax.axhline(0,color=INK,lw=.45)
    for j,sign in enumerate([1,-1,-1,1]):
        for h,col in enumerate([TEAL,PLUM]):
            lo = -1+j/2+h/4
            z = np.linspace(0,1,81)
            ax.axvspan(lo,lo+.25,color=tint(col,.085),lw=0)
            ax.plot(lo+z/4,sign*(-1)**h*np.sin(np.pi*z),c=col,lw=1.)
            ax.text(lo+.125,1.17,str(h+1),color=col,ha="center")
        if j:
            ax.axvline(-1+j/2,c=GRAY,ls=DOT,lw=.65)
        ax.text(-.75+j/2,-1.33,r"$+$" if sign==1 else r"$-$",ha="center")
    panel_tag(ax,"a","two groups in one cube",dx=-11)

    bx = axes_in(fig,3.63,.53,2.48,1.96)
    bx.set(xlim=(0,24.6),ylim=(0,26),xticks=[0,6,12,18,24],yticks=[0,6,12,18,24])
    bx.set_xlabel(r"log price $\log_2\lambda$")
    bx.set_ylabel(r"log cost in rows")
    x = np.linspace(0,24,241)
    for a,col in [(0,COBALT),(1,TEAL)]:
        for det,ls in [(True,"-"),(False,DASH)]:
            b = a if det else a+2
            cap = min(24,24/b) if b else 24
            y = np.minimum(cap,(2*x+24)/(2+b))
            bx.plot(x,y,c=col,lw=1.1,ls=ls)
            c = (cap*(2+b)-24)/2
            bx.plot(c,cap,"o",ms=4,mfc="white",mec=col,mew=.85)
    bx.text(1.2,23.25,"bounded",color=COBALT,fontsize=FS_NOTE)
    leader(bx,(6.3,22.6),(8,20),COBALT)
    bx.text(13.6,14.35,"Lipschitz",color=TEAL,fontsize=FS_NOTE)
    leader(bx,(16.4,16.05),(16,8+32/3),TEAL)
    bx.text(10.,2.05,"randomized",fontsize=FS_NOTE)
    leader(bx,(13,3.8),(11.7,8),GRAY)
    leader(bx,(19,3.8),(20.2,12),GRAY)
    panel_tag(bx,"b",r"two prices, $d=4$, $r=1$",dx=-12)
    save(fig,"fig9_prices")


def fig_context():
    """A point per causal query and three policies at equal scalar cost."""
    data = np.loadtxt(Path(__file__).with_name("context.csv"),delimiter=",",skiprows=1)
    assert data.shape==(432,11)
    layers = (1,15,30)
    fig = new_figure(3.12)
    ax = axes_in(fig,.56,.605,2.32,2.13)
    ax.set_xscale("log")
    ax.set_yscale("log",base=2)
    ax.set(xlim=(8e-5,1.4),ylim=(1/95,186),xticks=[1e-4,1e-3,1e-2,1e-1,1],
           yticks=[1/64,1/4,4,65])
    ax.minorticks_off()
    ax.set_yticklabels([r"$1/64$",r"$1/4$",r"$4$",r"$65$"])
    ax.set_xlabel(r"effective fraction $n_{\rm eff}/n$")
    ax.axhline(65,color=CRIMSON,lw=.8,ls=DASH)
    for layer,col,mark in zip(layers,[COBALT,PLUM,TEAL],["o","^","s"]):
        y = data[data[:,1]==layer]
        x = y[:,8]/y[:,2]
        threshold = 128*y[:,9]/y[:,2]
        assert np.array_equal(threshold>65,y[:,4]<y[:,5])
        ax.plot(x,threshold,ls="none",marker=mark,ms=3.0,mfc=tint(col,.19),
                mec=col,mew=.55,alpha=.78,label=str(layer))
    ax.legend(loc="upper left",bbox_to_anchor=(.00,.89),ncol=1,handlelength=.8,handletextpad=.4,
              borderaxespad=.23,labelspacing=.22,title="layer",title_fontsize=FS_NOTE)
    panel_tag(ax,"a",r"matching row price $\lambda_*$",dx=-18)

    bx = axes_in(fig,3.68,.605,2.43,2.13)
    bx.set_yscale("log")
    bx.set(xlim=(-.66,6.66),ylim=(2e-5,3.0),xticks=[0,1,2.5,3.5,5,6],
           yticks=[1e-4,1e-3,1e-2,1e-1,1])
    bx.minorticks_off()
    bx.set_xticklabels([r"$4$k",r"$8$k"]*3)
    for xc in [1.75,4.25]:
        bx.axvline(xc,ls=DOT,color=RULE,lw=.55)
    for i,layer in enumerate(layers):
        bx.text(2.5*i+.5,-.226,f"layer {layer}",ha="center",transform=bx.get_xaxis_transform())
        for j,n in enumerate([4096,8192]):
            z=data[(data[:,1]==layer)&(data[:,2]==n)]
            assert len(z)==72
            y=np.median(z[:,[4,5,10]],axis=0)
            x=2.5*i+j
            bx.plot([x,x],[min(y),max(y)],color=RULE,lw=1.0,zorder=1)
            for v,c,mark,label in zip(y,[COBALT,TEAL,PLUM],["o","s","^"],["moments","top rows","mixed"]):
                bx.plot(x,v,marker=mark,mfc=tint(c,.14),mec=c,ms=5,mew=.95,
                        label=label if (i,j)==(0,0) else None)
    bx.legend(loc="lower left",handlelength=.8,handletextpad=.32,borderaxespad=0.,
              borderpad=.25,labelspacing=.55)
    panel_tag(bx,"b",r"median risk at $\lambda=65$",dx=-12)
    save(fig,"fig10_context")


def fig_selection():
    """The three scores, the two possible variable fits and the clause gap."""
    fig = new_figure(2.28)
    ax = axes_in(fig,.30,.49,1.55,1.42)
    ax.set(xlim=(-1.19,1.17),ylim=(-1.04,3.14),xticks=[-1,0,1],yticks=[0,1,math.e])
    ax.set_yticklabels(["0","1",r"$e$"])
    ax.set_xlabel(r"score $z$")
    x = np.linspace(-1,1,130)
    y = 1+np.expm1(1.)*x
    gap = math.e+math.exp(-1)-2.
    assert gap>1
    ax.plot(x,y,c=GRAY,lw=.9,ls=DASH)
    ax.plot(x,np.exp(x),c=COBALT,lw=1.12)
    ax.plot([-1,-1],[y[0],math.exp(-1)],c=CRIMSON,lw=1.37)
    ax.plot([-1,0,1],np.exp([-1,0,1]),"o",ms=4.3,mew=.9,mfc="white",mec=COBALT)
    ax.plot(-1,y[0],"o",ms=3.6,mew=.8,mfc="white",mec=GRAY)
    ax.text(-.49,-.65,r"$\Delta$",color=CRIMSON)
    leader(ax,(-.56,-.52),(-.99,-.28),CRIMSON)
    ax.text(-.78,1.84,r"$e^z$",color=COBALT)
    leader(ax,(-.57,1.67),(-.48,np.exp(-.48)+.1),COBALT)
    panel_tag(ax,"a","three scores",dx=-15)

    bx = axes_in(fig,2.42,.49,1.47,1.42)
    bx.set(xlim=(-.06,2.35),ylim=(-.12,2.22),xticks=[0,1,2],yticks=[0,1,2])
    bx.set_xlabel(r"coefficient $u_i$")
    x = np.linspace(0,2.31,100)
    bx.axhline(1,color=GRAY,lw=.7,ls=DASH)
    for s,col,mk in [(1.,TEAL,"o"),(.5,PLUM,"s")]:
        domain = x[s*x<=2.06]
        bx.plot(domain,s*domain,c=col,lw=1.08)
        bx.plot([1/s,1/s],[0,1],ls=DOT,c=col,lw=.65)
        bx.plot(1/s,1,marker=mk,ms=4.9,mec=col,mfc="white",mew=1.)
    bx.text(.50,1.65,r"$u_i$",color=TEAL)
    leader(bx,(.96,1.67),(1.48,1.48),TEAL)
    bx.text(1.28,.21,r"$u_i/2$",color=PLUM)
    leader(bx,(1.78,.52),(1.67,.82),PLUM)
    panel_tag(bx,"b","variable fits",dx=-12)

    cx = axes_in(fig,4.62,.49,1.53,1.42)
    cx.set(xlim=(-.45,3.45),ylim=(-.045,.57),xticks=range(4),yticks=[0,.25,.5])
    cx.set_yticklabels(["0",r"$1/4$",r"$1/2$"])
    cx.set_xlabel("true variables")
    cx.axhline(0,color=RULE,lw=.56)
    cx.axvspan(.61,1.39,color=tint(TEAL,.1),lw=0)
    for j in range(4):
        value=abs(1-(3+j)/4)
        col = TEAL if j==1 else CRIMSON
        cx.plot([j,j],[0,value],c=col,lw=1.)
        cx.plot(j,value,"o",ms=4.9,mfc=col if j==1 else "white",mec=col,mew=.95)
    panel_tag(cx,"c","clause residual",dx=-22)
    save(fig,"fig11_selection")


FIGURES = dict(support=fig_support, schatten=fig_schatten, bennett=fig_bennett,
               recovery=fig_recovery, tree=fig_tree, transcript=fig_transcript,
               resolution=fig_resolution, sampling=fig_sampling,
               prices=fig_prices, context=fig_context, selection=fig_selection)

if __name__ == "__main__":
    for name in sys.argv[1:] or FIGURES:
        if name not in FIGURES:
            raise SystemExit(f"Choose from {', '.join(FIGURES)}")
        FIGURES[name]()
    if sum(PROBLEMS):
        raise SystemExit(f"{sum(PROBLEMS)} label problems")
    print(f"Checked labels on {len(PROBLEMS)} figures.")
