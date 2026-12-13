#!/usr/bin/env python3
"""Finite checks of the paper, including Tables 2 and 3."""
from hashlib import sha256
from itertools import combinations_with_replacement, product
from math import ceil, comb, cosh, exp, expm1, factorial, pi, sqrt, tanh
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]


def supplement_digest():
    """Identify the proof and numerical sources without relying on Git state."""
    digest = sha256()
    names = ["lean/CertifiedAttention.lean","lean/Replay.lean","lean/lean-toolchain",
             "lean/lakefile.toml","lean/lake-manifest.json","verify_all.sh",
             "verification/requirements.txt","verification/context.csv"]
    for pattern in ("lean/CertifiedAttention/*.lean","verification/*.py"):
        names.extend(p.relative_to(ROOT).as_posix() for p in ROOT.glob(pattern))
    for name in sorted(names):
        checksum = sha256((ROOT/name).read_bytes()).hexdigest()
        digest.update(f"{checksum}  {name}\n".encode("utf-8"))
    return digest.hexdigest()


if __name__=="__main__" and sys.argv[1:]==["--id"]:
    print(supplement_digest())
    raise SystemExit

import numpy as np
from numpy.linalg import norm
from scipy.optimize import linprog
from scipy.special import softmax

RNG = np.random.default_rng(25115418)
TOL = 2e-10
PAPER = (ROOT/"paper"/"geometry_certified_attention.tex").read_text(encoding="utf-8")


def close(x, y, tol=TOL):
    np.testing.assert_allclose(x, y, atol=tol, rtol=tol)


def grid(d, m):
    return np.array(list(product((2*np.arange(m)+1-m)/m, repeat=d)))


def features(k, r):
    """Columns are all key monomials of total degree at most r."""
    return np.stack([k[:, j].prod(1) for t in range(r+1)
                     for j in combinations_with_replacement(range(k.shape[1]), t)], 1)


def geometry():
    for d in (2, 3, 8, 16):
        for _ in range(16):
            k = RNG.normal(size=(32, d))
            k /= np.maximum(norm(k, axis=1, keepdims=True), 1)
            B = RNG.normal(size=(d,d))
            k = k@B.T
            k -= k.mean(0)
            Q = RNG.normal(size=(d,d))
            S = Q@k.T/sqrt(len(k))
            assert np.linalg.svdvals(S).sum() <= norm(Q@B) + TOL
            K = RNG.normal(size=(d,d))
            U, s, Vt = np.linalg.svd(Q@K.T)
            # Balanced row factors recover every score; use exact second moments.
            P, T = np.sqrt(s)[:,None]*U.T, np.sqrt(s)[:,None]*Vt
            close(P.T@T, Q@K.T)
            for ell in (0, d//2, d-1):
                close(norm(P[ell:])*norm(T[ell:]), s[ell:].sum())
                close(norm(P[ell:].T@T[ell:]), norm(s[ell:]))
    for d in (2, 4, 8):
        K = np.vstack([np.eye(d), -np.eye(d)])
        K = np.tile(K, (2**d//(2*d), 1))
        V = np.where(abs(K[:, :d//2]).sum(1)>0, 1., -1.)
        W = grid(d, 2)*2/sqrt(d)
        Y = np.sign(W[:,0]*W[:,1])
        for k, v in [(K,V), (W,Y)]:
            close(k.T@k/len(k), np.eye(d)/d)
            close(features(k,1).T@v, 0)
            close(norm(k,axis=1), 1)
        for theta in (.05, .5, 1., np.log(2*d), 5., 10.):
            close(softmax(K[:,0]*theta)@V, (cosh(theta)-1)/(d+cosh(theta)-1))
            close(softmax(W[:,0]*theta)@Y, 0.)


def bracket(x):
    """Extremal exponential moments for centred scores."""
    v = np.mean(x*x)
    if v == 0:
        return 1., 1.
    def endpoint(a):
        return (a*a*np.exp(-v/a)+v*np.exp(a))/(a*a+v)
    return endpoint(x.min()), endpoint(x.max())


def summaries(k, v, r):
    # Centre the polynomial basis during preprocessing, equivalently to storing raw moments.
    centre = k.mean(0)
    x = k-centre
    moments = {}
    for j in range(r+2):
        for indices in combinations_with_replacement(range(k.shape[1]), j):
            monomial = x[:, indices].prod(1)
            mixed = monomial@v/len(v) if j <= r else None
            moments[indices] = monomial.mean(), mixed
    return len(k), centre, moments


def polynomial_terms(info, q, r):
    """Reconstruct both Taylor terms from the summary alone."""
    m, centre, moments = info
    A = m*exp(q@centre)
    vbar = moments[()][1]
    t, T = 0., np.zeros_like(vbar)
    for idx, (moment, mixed) in moments.items():
        coeff = np.prod([q[j]**idx.count(j)/factorial(idx.count(j)) for j in set(idx)])
        t += coeff*moment
        if len(idx) <= r:
            T += coeff*(mixed-vbar*moment)
    return A, vbar, t, T


def evaluate(info, q, r, theta, M, radius):
    """Algorithm 1's node calculation, with no access to individual keys or values."""
    A, vbar, t, T = polynomial_terms(info,q,r)
    b = exp(theta)*theta**(r+1)/factorial(r+1)
    gap = b*theta/(r+2)
    lo, hi = max(1., t-gap), t+gap
    return A*np.r_[hi, hi*vbar+T, 2*M*(hi-lo)+radius*b]


def frontiers():
    # Nonuniform frontiers, including singleton and constant-score cells.
    for _ in range(250):
        d = int(RNG.integers(1,5))
        q = RNG.normal(size=d)
        q *= RNG.uniform(.01, 3)/norm(q)
        K = RNG.normal(size=(45,d))
        V = RNG.normal(size=(45,3))
        V /= np.maximum(norm(V, axis=1, keepdims=True),1)
        K[:4] = K[0]
        p = softmax(K@q)
        B, A, U = np.zeros(3), 0., 0.
        total = np.zeros((4,5))
        for I in np.split(np.arange(len(K)), [1,4,12,24]):
            k, v = K[I], V[I]
            X = (k-k.mean(0))@q
            scale = len(I)*exp(q@k.mean(0))
            theta = norm(q)*norm(k-k.mean(0),axis=1).max()
            lo, hi = bracket(X)
            assert lo-TOL <= np.exp(X).mean() <= hi+TOL
            A += scale
            U += scale*hi
            B += scale*((1+X)@v)/len(I)
            for r in range(4):
                total[r] += evaluate(summaries(k,v,r),q,r,theta,1.,2.)
        assert norm(p@V-B/U) <= 1-A/U+TOL
        for row in total:
            assert norm(p@V-row[1:-1]/row[0]) <= row[-1]/row[0]+TOL


def level_queries():
    """Compare a sufficient level against dense attention at multiple orders and scales."""
    for d, g in [(1,256), (2,32), (3,8)]:
        k = grid(d,g)
        v = np.sin(k)/sqrt(d)
        q = RNG.normal(size=d)
        q /= norm(q)
        exact = softmax(k@q)@v
        for r, lip, eps in product(range(4), (False,True), (.005,.05,.25)):
            for t in range(g.bit_length()):
                h = 2*sqrt(d)*2**-t
                R = min(2.,h) if lip else 2.
                b = exp(h)*h**(r+1)/factorial(r+1)
                if t == g.bit_length()-1:
                    # The exact fallback reads all rows once.
                    close(sum(w*x for w,x in zip(softmax(k@q),v)),exact)
                    break
                if b*(R+4*h/(r+2)) > eps:
                    continue
                arrays = np.arange(len(k)).reshape((g,)*d)
                m = g//2**t
                groups = arrays.reshape((2**t,m)*d).transpose(
                    *range(0,2*d,2),*range(1,2*d,2)).reshape(-1,m**d)
                row = sum(evaluate(summaries(k[I],v[I],r),q,r,h,1.,R) for I in groups)
                bound = row[-1]/row[0]
                assert norm(exact-row[1:-1]/row[0]) <= bound+TOL and bound <= eps+2*TOL
                break


def probe_cost():
    """Recompute the first sufficient depth and rounded-up bound in each row of Table 3."""
    D, dv, r, d, g, eps = 64, 64, 1, 2, 256, .01
    entries = comb(D+r+1, r+1) + dv*comb(D+r, r)
    assert entries == 6305
    # The short-context diagnostic compares value-dependent entries at depth one, then both arrays at four.
    block = 128
    mixed = 2*dv*comb(D+r,r)
    assert (mixed,block*dv)==(8320,8192) and mixed >= block*dv
    assert (16*entries,block*(D+dv))==(100880,16384)
    for count in (mixed,block*dv,16*entries,block*(D+dv)):
        assert f"{count:,}".replace(',','{,}') in PAPER
    n = g**d
    assert comb(d+r+1, r+1) + dv*comb(d+r, r) == 198
    assert 2**12*comb(d+r,r)/n == .1875 and "0.1875" in PAPER
    def row(bound, values, beta, depth, err):
        leaves = 2**depth
        ratio = entries*leaves/(n*(D+dv))
        assert 0 <= err <= eps
        line = (f"{bound} & {values} & {beta} & {depth} & {leaves} & {ratio:.4f}"
                f" & {ceil(err*1e5)/1e5:.5f}")
        assert line in PAPER, line
        print(line)

    for lip, expected_depth in [(False,12), (True,10)]:
        for depth in range(n.bit_length()):
            h = 4*sqrt(d)*2**(-depth/d)
            radius = min(2., h) if lip else 2.
            b = exp(h)*h**(r+1)/factorial(r+1)
            err = 4*b*h/(r+2) + radius*b
            if err <= eps:
                break
        assert depth == expected_depth and 2**depth < n
        row("Diameter","$L=1$" if lip else "Bounded",1,depth,err)
    for t in range(g.bit_length()):
        theta = sqrt(d)*(g//2**t-1)/g
        b = exp(theta)*theta**2/2
        err = 4*b*theta/3 + 2*b
        if err <= eps:
            break
    assert d*t == 8
    row("Ball","Bounded",1,d*t,err)
    for beta,method in [(1,"Variance"),(1,"Grid"),(1,"Median"),(16,"Variance"),(16,"Grid")]:
        for t in range(g.bit_length()-1):
            a = g//2**t
            u = beta*a/g
            theta = sqrt(d)*beta*(a-1)/g
            v = (1-a**-2)*u*u/3
            z = (theta**2*exp(-v/theta)+v*exp(theta))/(theta**2+v)
            gamma = 1/8+(d-1)/(24*d)*(1-4/a**2)
            err = {"Variance":1-1/z,"Grid":-expm1(-v/2),"Median":-expm1(-gamma*u**2)}[method]
            if beta==16 and a==4 and method=="Variance":
                assert round(err,5)==.01033
                symmetric = 1-1/(1+v*(cosh(theta)-1)/theta**2)
                assert round(symmetric,5)==.00973 and symmetric<eps
            if err <= eps:
                break
        if (beta,method) in [(16,"Grid"),(1,"Median")]:
            assert tanh(2*u/(2*sqrt(2)))**2 > eps
        row(method,"Bounded",beta,d*t,err)


def peak_weights():
    """Check the geometric-sum factor in both adaptive lower bounds."""
    for g in (1, 2, 4, 16, 64):
        t = grid(1,g)[:,0]
        for beta in (1e-6, .25, 1., 4., 16., 128.):
            for x in (beta, beta/sqrt(2)):
                psi = -expm1(-2*x)/(2*x)
                peak = softmax(x*t).max()
                close(peak, expm1(-2*x/g)/expm1(-2*x))
                assert peak*g*psi <= 1+TOL
                if g > 1:
                    p = softmax((x*(t[:,None]+t)).ravel()).reshape(g,g)
                    groups = p.reshape(2,g//2,2,g//2).sum((0,2))
                    assert groups.max()*g**2*psi**2 <= 4+TOL


def hidden_signs():
    for d, g, t in [(1,64,2), (2,32,1), (3,8,1)]:
        k, m, h = grid(d,g), g//2**t, 2.**-t
        cell = np.floor((k+1)/(2*h)).astype(int)
        y = (k+1)/h-2*cell-1
        p = softmax(k[:,0])
        ids = cell@((2**t)**np.arange(d))
        mass = np.bincount(ids,weights=p)
        touched = RNG.choice([False,True], size=mass.size)
        touched[mass.argmax()] = False
        sign = np.where(touched,1.,-1.)
        for s in range(1,m.bit_length()):
            X = features(k,s-1)
            z = y[:,0].copy()
            F = np.ones(len(y))
            for _ in range(s):
                digit = np.where(z<0,-1.,1.)
                F *= digit
                z = 2*z-digit
            H = np.prod([tanh(h/2**j) for j in range(1,s+1)])
            W = np.cos(pi*z/2)*np.prod(np.cos(pi*y[:,1:]/2),1)
            amp = 2*h/(pi*sqrt(4**s+d-1))
            for v, lip in [(F,False),(F*amp*W,True)]:
                response = p@v
                if lip:
                    assert response >= H*amp*exp(-2)*(2/pi)**d-TOL
                    diff = abs(np.subtract.outer(v*sign[ids],v*sign[ids]))
                    assert (diff <= norm(k[:,None]-k[None,:],axis=2)+TOL).all()
                else:
                    close(response,H)
                alternate = v*sign[ids]
                close(v[touched[ids]],alternate[touched[ids]])
                close(p@(v-alternate),2*response*mass[~touched].sum())
                # The complete bundle agrees on each ancestor, even in partial
                # coordinate sweeps. All descendants of touched cubes agree rowwise.
                for level in range(d*t+1):
                    splits = 2**(level//d+(np.arange(d)<level%d).astype(int))
                    parent = (cell*splits//2**t)@((2**t)**np.arange(d))
                    for a in np.unique(parent):
                        I = parent==a
                        close(X[I].T@v[I],0)
                        close(X[I].T@alternate[I],0)
                        close(np.mean(v[I]**2),np.mean(alternate[I]**2))
                        close(abs(v[I]-v[I].mean()).max(),
                              abs(alternate[I]-alternate[I].mean()).max())
                        if level==d*t:
                            close(p[I]@v[I],response*mass[a])


def root_test():
    """A public-key root reply can certify the linear input in Figure 8(b)."""
    for g in (4,16,256):
        k = grid(2,g)
        x = k[:,0]
        # Leading two bits of each first-axis index give the four strips.
        parity = np.where(abs(x)>.5,1.,-1.)
        alt = x+parity/g
        assert abs(alt).max() <= 1
        F = features(k,1)
        fixed = F.T@x
        np.testing.assert_array_equal(F.T@alt,fixed)
        # All coordinates are dyadic and these sums are exact in float64.
        def gap(value_square_sum):
            return (value_square_sum-2*fixed[1]+x@x)/len(k)
        assert gap(x@x) == 0 and gap(alt@alt) == 1/g**2
        p = softmax(x)
        close(p@alt-p@x,tanh(.5)*tanh(.25)/g)


def residual_draws():
    """Use only cell summaries and the drawn rows, including repetitions."""
    clipped = False
    for d,g in [(1,8),(2,4)]:
        k = grid(d,g)
        q = np.arange(1.,d+1)
        q /= norm(q)
        groups = [np.flatnonzero((np.sign(k)==signs).all(1))
                  for signs in product((-1,1),repeat=d)]
        # Also check unequal cell sizes and a large enough score to activate clipping.
        cases = [(q,groups),(4*q,[np.arange(1),np.arange(1,len(k))])]
        for q,groups in cases:
            N = len(groups)
            draws = np.indices((len(k),)*N).reshape(N,-1).T
            for r,lip in product(range(4),(False,True)):
                v = np.sin(k)/sqrt(d) if lip else RNG.uniform(-1,1,size=(len(k),d))/sqrt(d)
                alpha = np.empty(len(k))
                Y = np.empty_like(v)
                D = np.empty(len(k))
                base,z0,u0 = 0.,0.,np.zeros(d)
                for I in groups:
                    info = summaries(k[I],v[I],r)
                    A, vbar, t, T = polynomial_terms(info,q,r)
                    base += A
                    alpha[I] = A/len(I)
                    z0 += A*t
                    u0 += A*(t*vbar+T)
                    x = (k[I]-info[1])@q
                    P = sum(x**i/factorial(i) for i in range(r+1))
                    D[I] = np.exp(x)-P-x**(r+1)/factorial(r+1)
                    Y[I] = (np.exp(x)-P)[:,None]*(v[I]-vbar)+D[I,None]*vbar
                    theta = abs(x).max()
                    radius = norm(v[I]-vbar,axis=1).max()
                    b = exp(theta)*theta**(r+1)/factorial(r+1)
                    assert np.max(abs(D[I])) <= b*theta/(r+2)+TOL
                    assert norm(Y[I],axis=1).max() <= b*(radius+theta/(r+2))+TOL
                alpha, z0, u0 = alpha/base, z0/base, u0/base
                prob = alpha[draws].prod(1)
                close(prob.sum(),1)
                numerator = u0+Y[draws].mean(1)
                denominator = z0+D[draws].mean(1)
                clipped |= (denominator<1-1e-8).any()
                estimate = numerator/np.maximum(1,denominator)[:,None]
                # Dense quantities enter only as an independent reference.
                z = np.exp(k@q).sum()/base
                exact = softmax(k@q)@v
                close(prob@denominator,z)
                close(prob@numerator,z*exact)
                mse = prob@(norm(estimate-exact,axis=1)**2)
                var_y = alpha@(norm(Y-alpha@Y,axis=1)**2)
                var_d = alpha@((D-alpha@D)**2)
                close(prob@((denominator-z)**2),var_d/N)
                close(prob@(norm(numerator-z*exact,axis=1)**2),var_y/N)
                assert mse <= 2*(var_y+var_d)/N+TOL
    assert clipped


def prices():
    """Two resolutions, the charged estimator, and the inverse capacity formula."""
    from scipy.spatial.distance import pdist

    rng = np.random.default_rng(109)
    for d,g,s,t,u in [(1,32,2,0,1),(1,128,3,1,3),(2,16,1,1,3),(2,32,2,1,2),(3,8,2,0,1)]:
        k = grid(d,g)
        n = len(k)
        h = g//2**t
        index = np.indices((g,)*d).reshape(d,-1).T
        address = index//h
        rest = index%h
        bits = np.array([(rest[:,0]//(h//2**j))%2 for j in range(1,s+1)])
        F = np.prod(2*bits-1,axis=0)
        width = np.full(d,g//2**u)
        width[0] //= 2**s
        rest[:,0] %= h//2**s
        box = np.column_stack((address,rest//width))
        _,groups = np.unique(box,axis=0,return_inverse=True)
        groups=groups.ravel()
        N,P = 2**(t*d),2**(u*d)
        assert (np.bincount(groups)==n//P).all() and groups.max()==P-1
        x = ((2*(rest%width)+1)/width)-1
        window = np.cos(np.pi*x/2).prod(1)
        signs = rng.choice([-1.,1.],size=P)
        prob = softmax(1.3*k[:,0])
        mass = np.bincount(groups,weights=prob)
        assert mass.max() <= exp(2*1.3)/P+TOL
        for smooth in (False,True):
            A = min(1.,2*2**(-u)/(np.pi*sqrt(4**s+d-1)))
            v = signs[groups]*F*(A*window if smooth else 1.)
            if smooth:
                assert (pdist(v[:,None]) <= pdist(k)+TOL).all()
            signal = np.bincount(groups,weights=prob*v)/mass
            close(signal,signs*signal[0]*signs[0])
            assert signal[0]*signs[0]>0
            for i in range(P):
                I = groups==i
                close(v[I]@features(k[I],s-1),0)
            # A whole ordered coarse node is invisible. Every finer node meets one cube.
            for depth in range(d*int(np.log2(g))+1):
                counts = 2**((depth+np.arange(d-1,-1,-1))//d)
                _,nodes = np.unique(index//(g//counts),axis=0,return_inverse=True)
                nodes = nodes.ravel()
                if depth<=d*t:
                    for j in range(P):
                        assert np.unique(nodes[groups==j]).size==1
                else:
                    assert np.unique(np.column_stack((nodes,address)),axis=0).shape[0]==2**depth
        # Verify the coarse approximation and the fine correction at a non-axial query.
        q = np.arange(1.,d+1)/d
        v = np.sin(k)
        w = softmax(k@q)
        coarse = np.zeros(d)
        Z = np.exp(k@q).sum()
        for c in np.unique(address,axis=0):
            I = (address==c).all(1)
            x = (k[I]-k[I].mean(0))@q
            poly = sum(x**j/factorial(j) for j in range(s))
            A,b,_,T = polynomial_terms(summaries(k[I],v[I],s-1),q,s-1)
            coarse += A*(poly.mean()*b+T)/Z
            w[I] -= A/(I.sum()*Z)*poly
        anchors=np.empty_like(v)
        _,cells=np.unique(index//(g//2**u),axis=0,return_inverse=True)
        for j in range(P):
            I = cells.ravel()==j
            anchors[I] = v[I][0]
        y = n*w[:,None]*(v-anchors)
        close(coarse+w@anchors+y.mean(0),softmax(k@q)@v)
        assert norm(v-anchors,axis=1).max() <= 2*sqrt(d)*2**(-u)+TOL

    for d,s,a,rand in product([1,2,4],[1,2,3],[0,1],[False,True]):
        b = a+(.5*d if rand else 0)
        eps = .125
        for price in (1.,2.,8.,65.,512.):
            # The unrestricted row term is absent for deterministic bounded values.
            val = (price**s/eps**d)**(1/(s+b))
            if b:
                val = min(val,eps**(-d/b))
            close(eps**d*val**b*max(1.,val/price)**s,1.)
            if price==1:
                close(val,eps**(-d/(s+b)))


def hierarchy_code():
    """Each order bit is read back only through sibling identities."""
    from math import log2
    d,g,eps,beta = 2,128,.01,.7
    k = grid(d,g)
    v = np.sin(2*k[:,0]-k[:,1])
    B = sqrt(d)*beta
    eta = eps*exp(-2*B)/2
    h=0
    while B**(h+1)/factorial(h+1)>eta:
        h+=1
    bits = ceil(log2(1+2/eta))
    indices = list(product(range(h+1),repeat=d))
    table = np.array([(v*np.prod(k**nu,axis=1)).mean() for nu in indices])
    code = np.floor((table+1)/eta).astype(int)
    encoded = ((code[:,None]>>np.arange(bits))&1).ravel()
    assert len(encoded)<=len(k)//4
    ids=np.arange(g*g).reshape(g,g).reshape(g//2,2,g//2,2).transpose(0,2,1,3).reshape(-1,2,2)
    siblings = np.where(np.pad(encoded,(0,len(ids)-len(encoded)))[:,None,None],ids,ids.transpose(0,2,1))
    decoded = (np.diff(siblings[:,0,:],axis=1).ravel()==1)[:len(encoded)]
    recovered = (decoded.reshape(-1,bits)@(1<<np.arange(bits)))*eta-1
    assert abs(table-recovered).max() <= eta+TOL
    for angle in np.linspace(0,np.pi*2,65):
        q = beta*np.array([np.cos(angle),np.sin(angle)])
        coeff = [np.prod([q[i]**j/factorial(j) for i,j in enumerate(nu)])
                 if sum(nu)<=h else 0 for nu in indices]
        estimate = recovered@coeff/np.exp(k@q).mean()
        assert abs(estimate-softmax(k@q)@v) <= eps


def adaptive_failures():
    """Exhaust all 256 sign inputs, conditional on a two-probe adaptive transcript."""
    n, N, beta = 32, 8, .5
    p = softmax(beta*grid(1,n)[:,0])
    mass = p.reshape(N,-1).sum(1)
    assert 2 < N/2*(-expm1(-2*beta)/(2*beta))
    signs = np.array(list(product((-1,1),repeat=N)))
    rows = np.kron(signs,[1,-1,-1,1])
    H = tanh(beta/(2*N))*tanh(beta/(4*N))
    outputs = rows@p
    close(outputs,H*(signs@mass))
    # First read the last cell. Its sign selects a second cell.
    second = np.where(rows[:,-4]>0,N-2,0)
    paths = np.stack([rows[:,-4],second,rows[np.arange(len(rows)),4*second]],axis=1)
    xi = H/(4*sqrt(N))
    for path in np.unique(paths,axis=0):
        I = (paths==path).all(1)
        U = np.ones(N,dtype=bool)
        U[[N-1,path[1]]] = False
        assert len(np.unique(signs[I][:,U],axis=0))==I.sum()==2**U.sum()
        assert mass[U].sum() >= .5
        a = H*mass[U]
        for guess in [0.,xi,-2*xi,outputs[I].mean()]:
            error = outputs[I]-guess
            b = H*(path[0]*mass[-1]+path[2]*mass[path[1]])-guess
            T = b*b+a@a
            close(np.mean((error/H)**2),T/H**2)
            close(np.mean((error/H)**4),(3*T**2-2*b**4-2*(a**4).sum())/H**4)
            assert T >= 4*xi**2
            assert np.mean(abs(error)>xi) >= 3/16


def radius(k,p):
    return linear_recovery(features(k,1), p)


def linear_recovery(X,p):
    """The two linear programs in the finite optimal recovery formula."""
    n,m = X.shape
    dual = linprog(-p,A_eq=X.T,b_eq=np.zeros(m),bounds=(-1,1),method="highs")
    primal = linprog(np.r_[np.zeros(m),np.ones(n)],
                     A_ub=np.block([[X,-np.eye(n)],[-X,-np.eye(n)]]),b_ub=np.r_[p,-p],
                     bounds=[(None,None)]*m+[(0,None)]*n,method="highs")
    assert dual.success and primal.success
    close(primal.fun, -dual.fun, 2e-7)
    return primal.fun, -dual.fun


def median_error(k, q):
    x = (k-k.mean(0))@q
    c = np.cosh(x)
    return abs(c-np.median(c)).sum()/c.sum()


def symmetric_keys():
    k = np.array([[-1.,1.],[0.,0.],[1.,1.]])
    q = np.array([1.,0.])
    close(radius(k,softmax(k@q)),0.,2e-7)
    assert median_error(k,q) > 0.
    # Repeated rows, rank deficiencies, a large atom at zero and arbitrary directions.
    for d in (1, 2, 5, 10):
        for m in (1, 3, 12, 30):
            block = RNG.uniform(-1, 1, size=(m,d))
            for zeros in (0, 1, 2*m):
                k = np.vstack([block, -block, np.zeros((zeros,d))]) + RNG.normal(size=d)
                q = RNG.normal(size=d)
                q *= 1.5/norm(q)
                close(radius(k, softmax(k@q)), median_error(k,q), 2e-7)


def product_threshold():
    k = grid(2,4)
    full = grid(2,8)
    # All seven nodes of the truncated binary tree, including the two half-grids.
    masks = [np.ones(len(full),dtype=bool),full[:,0]<0,full[:,0]>0]
    masks += [(np.sign(full)==s).all(axis=1) for s in product((-1,1),repeat=2)]
    X = np.hstack([mask[:,None]*features(full,1) for mask in masks])
    for q, expected in [(np.array([.8,.6]),.119496), (np.ones(2)/sqrt(2),.115276)]:
        risk = median_error(k,q)
        close(radius(k,softmax(k@q)),risk,2e-7)
        assert round(risk,6) == expected
        # Scale q by two to keep the centered leaf scores fixed under translation.
        close(linear_recovery(X,softmax(full@(2*q))),risk,2e-7)
    for d, a in [(2,2),(2,4),(2,8),(3,2),(3,4),(5,2)]:
        k = grid(d,a)
        Z = np.sign(k[:,:2])
        v = Z.prod(1)
        groups = np.unique(np.c_[k[:,:2]-Z/2,k[:,2:]],axis=0,return_inverse=True)[1].ravel()
        assert (np.bincount(groups)==4).all()
        for u in (.025,.25,.5,1.,2.,4.):
            q = np.r_[u/sqrt(2),u/sqrt(2),np.zeros(d-2)]
            p = softmax(k@q)
            H = tanh(u/(2*sqrt(2)))**2
            hi = -expm1(-(1-a**-2)*u*u/6)
            close(p@v,H)
            optimum, _ = radius(k,p)
            close(optimum, median_error(k,q), 2e-7)
            assert H-2e-7 <= optimum <= hi+2e-7
            if a in (2,4):
                close(optimum,H,2e-7)
            for _ in range(8):
                mask = RNG.uniform(size=len(v))<RNG.uniform()
                touched = np.bincount(groups,weights=mask)>0
                w = v*np.where(touched[groups],1.,-1.)
                close(v[mask],w[mask])
                close(features(k,1).T@w,0.)
                close(p@(v-w),2*H*p[~touched[groups]].sum())
            q = RNG.normal(size=d)
            q *= u/norm(q)
            result = radius(k,softmax(k@q))
            close(result, median_error(k,q), 2e-7)
            assert result[0]<=hi+2e-7


def planar():
    """All octants, both sides of the breakpoint, and the sharp direction."""
    k = grid(2,4)
    tau = (sqrt(10)-1)/3
    sharp = (1+sqrt(10))/32
    angles = np.r_[np.linspace(0,2*pi,8001),np.arctan([1/3,tau])]
    q = np.array([np.cos(angles),np.sin(angles)])
    b, a = np.sort(abs(q),axis=0)
    z = k@q
    m = a/2
    assert ((abs(z)<m-1e-13).sum(axis=0)<=8).all()
    assert ((abs(z)>m+1e-13).sum(axis=0)<=8).all()
    coefficient = np.maximum(a*a/8,(a*a+3*a*b)/16)
    close(abs(z*z-m*m).mean(axis=0)/2,coefficient)
    close(coefficient[-1],sharp)
    close(coefficient.max(),sharp)
    for u in (.01,.1,.25,.5,1.,2.,4.):
        c = np.cosh(u*z)
        exact = abs(c-np.cosh(u*m)).sum(axis=0)/c.sum(axis=0)
        close(exact,abs(c-np.median(c,axis=0)).sum(axis=0)/c.sum(axis=0))
        leading = u**2 * coefficient
        assert (leading/cosh(2*u)-TOL <= exact).all()
        assert (exact <= leading*cosh(2*u)+TOL).all()
        if u <= 1:
            assert abs(exact-leading).max() <= sharp*(cosh(2)-1)*u**4 + TOL
        for j in [0,1000,-2,-1]:
            close(radius(k,softmax(u*z[:,j])),exact[j],2e-7)


def median_bound():
    """Check the line inequality, the product ratio and the four new cases of Figure 7."""
    for a in [2,4,6,8,16,32,64]:
        z = (2*np.arange(a)+1-a)/a
        for scale in [0.,.03125,.75,3.]:
            centered = np.cosh(scale*(2*np.arange(a//2)+1-a//2)/a).sum()
            for offset in np.linspace(-1.25,1.25,41):
                y = np.cosh(offset+scale*z)
                assert abs(y-cosh(scale/2)).sum() <= y.sum()-2*centered+TOL
        if a not in (8,16,32,64):
            continue
        u = .25
        limit = -expm1(-(1/8+(1-4/a**2)/48)*u**2)
        assert limit <= .01 < -expm1(-(1-a**-2)*u**2/6)
        assert tanh(2*u/(2*sqrt(2)))**2 > .01
        # One octant covers all planar directions by reflections and coordinate exchange.
        for t in np.array_split(np.linspace(0,pi/4,4097),64):
            x,y = u*np.cos(t),u*np.sin(t)
            c = np.cosh(x[:,None,None]*z[None,:,None]+y[:,None,None]*z[None,None,:])
            den = c.sum((1,2))
            median = np.median(c,axis=(1,2))
            optimum = abs(c-median[:,None,None]).sum((1,2))/den
            candidate = abs(c-np.cosh(x[:,None,None]/2)).sum((1,2))/den
            product_bound = 1-1/(np.cosh(x/2)*np.cosh(y[:,None]*z).mean(1))
            assert (optimum <= candidate+TOL).all()
            assert (candidate <= product_bound+TOL).all()
            assert (product_bound <= limit+TOL).all()
    for d,a in [(2,6),(3,4),(3,8),(4,6),(5,4)]:
        k = grid(d,a)
        for u in [.01,.25,1.,4.]:
            for _ in range(16):
                q = RNG.normal(size=d)
                q *= u/norm(q)
                c = np.cosh(k@q)
                eta = abs(c-np.median(c)).sum()/c.sum()
                gamma = (1-a**-2)/6-(1-4/a**2)/(24*d)
                assert eta <= -expm1(-gamma*u**2)+TOL


def mixed_recovery():
    """Adding row indicators is equivalent to deleting their errors from the fit."""
    rng = np.random.default_rng(2765)
    k = rng.normal(size=(32,3))
    p = softmax(k@rng.normal(size=3))
    cells = np.arange(len(p)).reshape(4,8)
    F = features(k,1)
    A = np.column_stack([F*np.isin(np.arange(len(p)),I)[:,None] for I in cells])
    for top in (0,4,9,16,27,32):
        rows = np.argsort(-p)[:top]
        padded = np.column_stack([A,np.eye(len(p))[:,rows]])
        keep = ~np.isin(np.arange(len(p)),rows)
        risks = linear_recovery(padded,p)
        trimmed = sum(linear_recovery(F[U],p[U])[0] for I in cells if len(U:=I[keep[I]]))
        close(risks,[trimmed,trimmed],2e-7)


def allocation():
    """One extra row can be more valuable at a small softmax weight."""
    k = np.array([-1.,0.,1.,1.])[:,None]
    p = softmax(k[:,0])
    for j,risk in [(0,0.),(2,(cosh(1)-1)/np.exp(k).sum()),(3,(cosh(1)-1)/np.exp(k).sum())]:
        I = np.arange(len(k))!=j
        close(linear_recovery(features(k[I],1),p[I]),[risk,risk],2e-7)

    # Rank-deficient and repeated keys, including retained sets of lower rank.
    from itertools import combinations
    def curve(F,p):
        r = np.linalg.matrix_rank(F)
        losses = []
        for I in combinations(range(len(p)),r):
            H = F[list(I)]
            if np.linalg.matrix_rank(H)!=r:
                continue
            a = np.linalg.lstsq(H,p[list(I)],rcond=None)[0]
            losses.append(np.r_[0.,np.cumsum(np.sort(abs(p-F@a)))][::-1])
        return np.min(losses,axis=0)

    k = np.array([[-1,0],[0,0],[1,0],[1,0],[-1,1],[-1,1],[0,1],[2,1]])
    F = features(k,1)
    p = softmax(k@np.array([.75,-.5]))
    for cells in ([np.arange(8)],np.arange(8).reshape(2,4)):
        best = np.array([0.])
        for I in cells:
            c = curve(F[I],p[I])
            best = np.array([min(best[i]+c[j-i] for i in range(len(best)) if 0<=j-i<len(c))
                             for j in range(len(best)+len(c)-1)])
        A = np.column_stack([F*np.isin(np.arange(8),I)[:,None] for I in cells])
        for b in range(8):
            brute = min(linear_recovery(A[list(U)],p[list(U)])[0]
                        for U in combinations(range(8),8-b))
            close(best[b],brute,2e-7)
        close(best[8],0.)


def nested_purchases():
    """Inherited affine coefficients versus direct LPs on every eligible purchase."""
    from itertools import combinations
    def compare(x,limit,raw):
        F = features(np.array(x)[:,None],1)
        p = softmax(F[:,1])
        fits = [np.zeros(len(p))]
        for i,j in combinations(range(len(x)),2):
            if x[i]!=x[j]:
                fits.append(F@np.linalg.solve(F[[i,j]],p[[i,j]]))
        err = abs(p-np.array(fits))
        nodes = []

        def tree(I):
            H = np.full((len(fits),3,raw+1),np.inf)
            if len(I)==1:
                H[:,0,0] = err[:,I[0]]
                H[:,0,1] = 0
                return H
            L,R = [tree(J) for J in np.split(I,2)]
            for m in range(3):
                for b in range(raw+1):
                    H[:,m,b] = np.min([L[:,i,j]+R[:,m-i,b-j]
                                       for i in range(m+1) for j in range(b+1)],axis=0)
            if len(I)<limit:
                return H
            nodes.append(F*np.isin(np.arange(len(p)),I)[:,None])
            C = H.copy()
            C[:,1:] = np.minimum(H[:,1:],H[:,:-1].min(0))
            return C

        root = tree(np.arange(len(p)))[0]
        for m in range(3):
            for b in range(raw+1):
                if 2*m+b>4:
                    continue
                best = 1.
                for S in combinations(nodes,m):
                    A = np.column_stack(S) if m else None
                    for J in combinations(range(len(p)),b):
                        U = np.delete(np.arange(len(p)),J)
                        loss = linear_recovery(A[U],p[U])[0] if m else p[U].sum()
                        best = min(best,loss)
                close(root[m,b],best,2e-7)
        return root

    compare([-2,-2,1,3,0,4,-1,2],2,4)
    keys = [2,2,3,3]+[0,0,1,1]*3
    R = compare(keys,4,4)
    # The first four rows can override the root. A complete two-cell partition cannot.
    p = softmax(np.array(keys,dtype=float))
    x = np.array(keys)[:,None]
    split = sum(linear_recovery(features(x[I],1),p[I])[0] for I in np.split(np.arange(16),2))
    assert R[2,0]<1e-12 and R[1,2]>.07 and split>.28


def selection_gap():
    """Exact row-basis enumeration on every positive triple family on four variables."""
    from fractions import Fraction
    from itertools import combinations
    from math import gcd

    def interpolate(rows):
        # Integer row elimination on [4F | 4y]. A missing pivot means dependence.
        a = [list(row) for row in rows]
        for i in range(len(a)):
            pivot = next((j for j in range(i,len(a)) if a[j][i]),None)
            if pivot is None:
                return None
            a[i],a[pivot] = a[pivot],a[i]
            for j in range(len(a)):
                if i==j or not a[j][i]:
                    continue
                r = [a[i][i]*x-a[j][i]*y for x,y in zip(a[j],a[i])]
                g = gcd(*r) or 1
                a[j] = [x//g for x in r]
        return tuple(Fraction(r[-1],r[i]) for i,r in enumerate(a))

    t = 4
    clauses = list(combinations(range(t),3))
    # Two anchors, two rows for each variable, then all distinct clauses.
    fixed = [[4,z*4]+[0]*t+[0] for z in (0,1)]
    fixed += [[4,-4]+[scale*int(i==j) for j in range(t)]+[4]
              for i in range(t) for scale in (4,2)]
    design = fixed+[[4,-4]+[int(i in C) for i in range(t)]+[4] for C in clauses]
    # Every subfamily contains a full-rank anchor and variable design.
    # The union of basis fits contains the minimizer of every such subproblem.
    fits = {a for rows in combinations(design,t+2) if (a:=interpolate(rows)) is not None}
    err = [[abs(sum(x*y for x,y in zip(a,row[:-1]))-row[-1])/4 for row in design] for a in fits]
    assert all(isinstance(x,Fraction) for e in err for x in e)
    delta = exp(1)+exp(-1)-2
    for mask in product((0,1),repeat=len(clauses)):
        active = [i for i,b in enumerate(mask) if b]
        yes = any(all(sum(v[j] for j in clauses[i])==1 for i in active)
                  for v in product((0,1),repeat=t))
        idx = [0,1]*(t+1)+list(range(2,len(fixed)))+[len(fixed)+i for i in active]
        n = len(idx)
        assert n==4*t+2+len(active)
        T,keep = min((sum(e[idx[i]] for i in K),K) for e in err
                     for K in [sorted(range(n),key=lambda i:e[idx[i]])[:n-t]])
        assert (T==0)==yes and (yes or T>=Fraction(1,13))
        if yes:
            read = set(range(n))-set(keep)
            v = [2*(t+1)+2*i in read for i in range(t)]
            assert all(sum(v[j] for j in clauses[i])==1 for i in active)
        # Independently certify the chosen purchase on the actual exponential weights.
        F = np.asarray(design,dtype=float)[idx,:-1]/4
        pr = softmax(F[:,1])
        Z = np.exp(F[:,1]).sum()
        risk = delta*float(T)/Z
        close(linear_recovery(F[keep],pr[keep]),[risk,risk],2e-7)
        assert (yes or risk>1/(40*n)) and pr.min()>1/(40*n)
        assert 2*t+2 < min(n,2*(t+2)) and (n+1)//2+t<n


def endpoint_sizes():
    """A two-point law attains the cap for each empirical cell size."""
    assert r"\sqrt{|C|-1}\,\sigma_C" in PAPER
    for m in (8,128):
        s = sqrt(m-1)
        x = np.r_[s,np.full(m-1,-1/s)]
        close(x.mean(),0)
        close(np.mean(x**2),1)
        close(x.max(),sqrt((m-1)*np.mean(x**2)))
        assert (r"\sqrt7" if m==8 else r"\sqrt{127}\,\sigma_C") in PAPER


def check_context(data):
    """All reported comparisons, with or without an independent model run."""
    assert data.shape==(432,11) and np.isfinite(data).all()
    ids = list(product(range(1,9),(1,15,30),(4096,8192),range(1,10)))
    np.testing.assert_array_equal(data[:,:4],ids)
    _,layer,n,_,mom,raw,bound,error,neff,match,mixed = data.T
    assert np.all((bound>.83)&(bound<=1)&(error<=bound)&(mom<=bound+2e-7))
    assert np.all((neff>=1)&(neff<=n)&(match>=1)&(match<=n))
    wins = mom<raw
    np.testing.assert_array_equal(match>65*n/128,wins)
    first = layer==1
    assert [np.sum(wins&(n==m)) for m in (4096,8192)]==[10,8]
    assert np.all(first[wins]) and np.all(neff[wins]/n[wins]>.28)
    assert np.any(neff[~wins]/n[~wins]>.40)
    assert all(np.median(neff[layer==ell])<6 for ell in (15,30))
    best = np.minimum(mom,raw)
    gap = mixed-best
    tol = 1e-5
    for group,counts in [(first,(110,34,0)),(~first,(9,264,15))]:
        g = gap[group]
        assert (np.sum(g < -tol),np.sum(g > tol),np.sum(abs(g)<=tol))==counts
    assert np.all(mixed<.1) and np.sum(best>.1)==np.sum((best>.1)&first)==51
    assert np.sum(error<=.1)==106 and np.sum(bound<=.1)==0
    assert round(float(mixed.max()),5)==.05260


def context_table():
    data = np.loadtxt(Path(__file__).with_name("context.csv"),delimiter=",",skiprows=1)
    check_context(data)


def table():
    for u in (.25, .5, 1., 2., 4.):
        row = [f"{u:.2f}"]
        for a in (4, 8, 16):
            k = grid(2,a)
            q = np.full(2,u/sqrt(2))
            errors = (*radius(k,softmax(k@q)), median_error(k,q))
            values = {f"{x:.6f}" for x in errors}
            assert len(values)==1, errors
            row.append(values.pop())
        row.append(f"{-expm1(-u*u/6):.6f}")
        row.append(f"{-expm1(-7*u*u/48):.6f}")
        line = " & ".join(row)
        assert line in PAPER, line
        print(line)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    digest = supplement_digest()
    print("Supplement SHA-256",digest)
    assert digest[:16] in PAPER, "The supplement fingerprint in the manuscript is stale."
    for test in [geometry, frontiers, level_queries, probe_cost, peak_weights, hidden_signs,
                 symmetric_keys, product_threshold, planar, table, root_test, residual_draws,
                 adaptive_failures, median_bound, prices, hierarchy_code, mixed_recovery,
                 endpoint_sizes, context_table, allocation, nested_purchases, selection_gap]:
        test()
        print(f"{test.__name__} passed")

