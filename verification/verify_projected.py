#!/usr/bin/env python3
"""Seeded CPU checks of Theorems 5(iii), 8 and 9. Run with [--quick].

A pivoted QR gives an independent orthogonal complement. The scan retains just
unnormalized Xᵀw and squared mass. Its two energy reconstructions use the Gram
pseudoinverse and a triangular solve respectively, neither revisiting cold rows.
"""
import argparse
from collections import Counter

import numpy as np
from numpy.linalg import norm
from scipy.linalg import qr, solve_triangular


RNG = np.random.default_rng(20261212)
COUNTS, FAIL, WORST = Counter(), Counter(), Counter()
COVERAGE = Counter()
TOL = 2e-10  # relative to input scale, not to a difference that may vanish


def check(name, excess, scale=1.0):
    """Supply absolute discrepancy for equalities and left minus right for bounds."""
    COUNTS[name] += 1
    error = float(excess) / max(float(scale), np.finfo(float).tiny)
    WORST[name] = max(WORST[name], error)
    if not np.isfinite(error) or error > TOL:
        FAIL[name] += 1
        if sum(FAIL.values()) <= 5:
            print("FAIL:", name, "scaled discrepancy", error)


def rotations(angle):
    c, s = np.cos(angle), np.sin(angle)
    return np.stack((c, -s, s, c), axis=-1).reshape(-1, 2, 2)


def rotary(n, f, g):
    j = np.arange(n)
    B = RNG.standard_normal((2, 2))
    J = np.array([[0, -1], [1, 0]])
    plus, minus = (B - J @ B @ J) / 2, (B + J @ B @ J) / 2
    block = (rotations(j * f) @ B @ rotations(-j * g)).mean(axis=0)
    a, b = (abs(np.exp(1j * j * omega).mean()) for omega in (f - g, f + g))
    predicted = (a * norm(plus)) ** 2 + (b * norm(minus)) ** 2
    check("5(iii) rotary Pythagoras", abs(norm(block) ** 2 - predicted), norm(B) ** 2)


def segment(K, V, W, scores, w, Z):
    m, d = K.shape
    X = np.column_stack((K, np.ones(m)))
    B, _, rank, _ = np.linalg.lstsq(X, V, rcond=1e-12)
    R = X @ B - V
    A = W @ R.T
    Q, T, perm = qr(X, mode="full", pivoting=True)
    basis, complement = Q[:, :rank], Q[:, rank:]
    G = np.linalg.pinv(X.T @ X, rcond=1e-12, hermitian=True)
    COVERAGE["segments"] += 1
    COVERAGE["rank deficient"] += int(rank < min(X.shape))
    COVERAGE["wide"] += int(m < d + 1)
    check("8(i) normal equations", norm(X.T @ R), norm(X) * norm(V))
    check("9(i) full projector kernel", norm(R.T @ basis), norm(V))
    check("9(i) Gram projector", norm(X @ G @ X.T - basis @ basis.T), np.sqrt(rank))
    change = X @ RNG.standard_normal(B.shape)
    alt = R + change
    check("8(ii) Gram split", norm(alt.T @ alt - R.T @ R - change.T @ change),
          norm(V) ** 2 + norm(change) ** 2)
    check("8(ii) Gram order", -np.linalg.eigvalsh(alt.T @ alt - R.T @ R)[0],
          norm(V) ** 2 + norm(change) ** 2)
    _, singular, vh = np.linalg.svd(A, full_matrices=False)
    sigma, amplitude = singular[0], norm(V) * norm(W)
    check("8(ii) spectral optimality", sigma - norm(W @ alt.T, 2), amplitude)
    if sigma > amplitude * 1e-7:
        check("9(ii) leading direction orthogonal", norm(basis.T @ vh[0]))
        check("9(ii) leading direction equality", abs(norm(A @ vh[0]) - sigma), sigma)

    p = w / Z
    # Remove the affine part of the *unmasked* exponential about the mean score.
    s = scores - scores.mean()
    remainder = (np.expm1(s) - s) * np.exp(scores.mean()) / Z
    check("9(i) full-segment curvature", norm(complement.T @ (p - remainder)), norm(p))
    row_norms = norm(A, axis=0)
    greedy = np.argsort(-p, kind="stable")
    half = m // 2
    for order in (greedy, RNG.permutation(m)):
        moment, energy = w @ X, p @ p
        cold = p.copy()
        for k in range(m + 1):
            # All small prefixes; include one cold row, the empty mask and the full mask.
            if m <= 32 or k in (0, 1, 2, half, m - 2, m - 1, m) or k % 8 == 0:
                COVERAGE["masks"] += 1
                COVERAGE["partial"] += int(0 < k < m)
                perp = complement @ (complement.T @ cold)
                fit, flat = basis @ (basis.T @ cold), cold.mean()
                raw, centered, projected = norm(cold), norm(cold - flat), norm(perp)
                error = A @ cold
                row, spec = row_norms @ cold, sigma * projected
                check("9(i) residual identity", norm(error - A @ perp), amplitude * raw)
                check("9(i) row or projected bound", norm(error) - min(row, spec), amplitude * raw)
                check("9(i) projected <= centred", projected - centered, raw)
                check("9(i) centred <= raw", centered - raw, raw)
                check("9(i) gain over centring", abs(centered**2 - projected**2 - norm(fit-flat)**2), raw**2)
                check("9(i) Pythagorean identity", abs(raw**2 - projected**2 - fit @ fit), raw**2)
                # Only the right sides below have access to literal cold weights.
                b = moment / Z
                y = solve_triangular(T[:rank, :rank], b[perm[:rank]], trans="T")
                check("9(i) scan moment", norm(b - X.T @ cold), norm(X) * norm(p))
                check("9(i) scan squared mass", abs(energy - raw**2), p @ p)
                check("9(i) Gram scan identity", abs(energy - b @ G @ b - projected**2), p @ p)
                check("9(i) QR scan identity", abs(energy - y @ y - projected**2), p @ p)
                if k == half and order is not greedy:
                    sample = error, min(row, spec)
                    if projected > 1e-6 * raw and norm(W) > 0:
                        z = W[np.argmax(norm(W, axis=1))]
                        sharp = np.outer(perp / projected, z / norm(W @ z))
                        check("9(ii) rank-one normal equations", norm(X.T @ sharp), norm(X) * norm(sharp))
                        check("9(ii) rank-one unit factor", abs(norm(W @ sharp.T, 2) - 1))
                        check("9(ii) fixed-weight attainment", abs(norm(W @ sharp.T @ cold) - projected), raw)
            if k < m:
                j = order[k]
                moment -= w[j] * X[j]
                energy -= p[j] ** 2
                cold[j] = 0.0
    return sample


def trial(m, d, i):
    # Three segments of one head: generic, dependent columns, and constant keys.
    full = RNG.standard_normal((m, d))
    r = max(1, min(d // 2, m // 3))
    low = RNG.standard_normal((m, r)) @ RNG.standard_normal((r, d)) / np.sqrt(r)
    keys = (full, low, np.tile(RNG.standard_normal(d), (m, 1)))
    q = RNG.standard_normal(d)
    q *= (0, 1e-6, 0.05, 0.5, 1, 3, 8, 13)[i % 8] / norm(q)
    scores = np.stack([K @ q for K in keys])
    scores -= scores.max()
    weights = np.exp(scores)
    W = RNG.standard_normal((5, 7))
    if i % 5 == 1:
        W[1:] = W[0]
    if i % 11 == 10:
        W.fill(0)
    total, bound = np.zeros(5), 0.0
    for K, s, w in zip(keys, scores, weights):
        V = RNG.standard_normal((m, 7)) if i % 7 != 6 else K @ RNG.standard_normal((d, 7))
        error, price = segment(K, V, W, s, w, weights.sum())
        total += error
        bound += price
    check("9(i) mixed-mask segment sum", norm(total) - bound, max(1, bound))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--quick", action="store_true", help="short CPU smoke test")
    quick = parser.parse_args().quick
    np.seterr(over="raise", divide="raise", invalid="raise")
    for i in range(120 if quick else 2400):
        f, g = RNG.uniform(-np.pi, np.pi, 2)
        rotary(int(RNG.integers(1, 512)), f, (f, -f, g, f + 1e-9)[i % 4])
    for m, d in ((1, 1), (3, 1), (6, 2), (8, 9), (12, 5), (24, 6), (33, 12), (64, 16),
                 (96, 8), (128, 64), (192, 32), (192, 128)):
        for i in range(3 if quick else 32):
            trial(m, d, i)
    X = np.column_stack(([-1, 0, 1], np.ones(3)))
    perp = np.eye(3) - X @ np.linalg.pinv(X)
    for p, expected in (([1, 2, 4], 1), ([1, 2, 0], 3), ([0, 2, 4], 0)):
        check("Algorithm 1 eviction example", abs(np.sqrt(6) * norm(perp @ p) - expected))
    print("Coverage:", dict(COVERAGE))
    for name, count in COUNTS.items():
        print(f"{name:40s} {count:6d} checks  worst {WORST[name]:.3g}  counterexamples {FAIL[name]}")
    print(f"TOTAL {sum(COUNTS.values())} checks of {len(COUNTS)} relations, {sum(FAIL.values())} counterexamples")
    return bool(FAIL)


if __name__ == "__main__":
    raise SystemExit(main())
