#!/usr/bin/env python3
"""
Direction 1: Log-Semiring Fast Multipole / Geometry-Partitioned Ellipsoidal Cumulant Tree.
Real-LLM CPU Falsification & Verification Suite (Qwen/Qwen2.5-0.5B & Qwen/Qwen3-0.6B on 8K PG-19).
No GPU, no heuristics, no magic numbers.
"""
from __future__ import annotations

import argparse
import json
import math
import os
import time

# Prevent OpenBLAS/MKL thread oversubscription on small d x d eigendecompositions
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ.setdefault(_v, "1")

from dataclasses import dataclass
from typing import Dict, List, Optional, Tuple

import numpy as np
import torch

OUT_DIR = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "results")
PG19_PATH = os.path.join(OUT_DIR, "pg19_book.txt")
RUNGS = [1024, 2048, 4096, 8192]
NQ_PER_RUNG = 16
MAX_SEQ = RUNGS[-1] - 1 + NQ_PER_RUNG  # 8207
B_GPU = 64


# =============================================================================
# Part 1: Extract real post-RoPE (K, Q, V) traces from cached HF models on PG-19
# =============================================================================

def extract_model_trace(model_name: str, short_name: str) -> str:
    cache_path = os.path.join(OUT_DIR, f"trace_{short_name}_pg19_{MAX_SEQ}.npz")
    if os.path.exists(cache_path):
        print(f"[extract] Using cached trace: {cache_path}", flush=True)
        return cache_path

    from transformers import AttentionInterface, AutoModelForCausalLM, AutoTokenizer
    from transformers.integrations.sdpa_attention import sdpa_attention_forward

    torch.set_grad_enabled(False)
    torch.set_num_threads(4)

    with open(PG19_PATH, "r") as f:
        text = f.read()

    tok = AutoTokenizer.from_pretrained(model_name, local_files_only=bool(os.environ.get("HF_HUB_OFFLINE")))
    ids = tok(text[:60000])["input_ids"][:MAX_SEQ]
    assert len(ids) == MAX_SEQ

    q_positions = []
    for n in RUNGS:
        q_positions.extend(range(n - 1, n - 1 + NQ_PER_RUNG))
    q_pos_arr = np.array(q_positions, dtype=np.int64)
    q_pos_t = torch.from_numpy(q_pos_arr)

    store: Dict[str, dict] = {"K": {}, "V": {}, "Q": {}}
    meta: Dict[str, float] = {}

    def cap_attn(module, query, key, value, attention_mask, scaling=None, dropout=0.0, **kw):
        l = module.layer_idx
        store["K"][l] = key[0].to(torch.float16).numpy().copy()
        store["V"][l] = value[0].to(torch.float16).numpy().copy()
        store["Q"][l] = query[0][:, q_pos_t, :].float().numpy().copy()
        meta["scaling"] = float(scaling if scaling is not None else key.shape[-1] ** -0.5)
        return sdpa_attention_forward(module, query, key, value, attention_mask, dropout=dropout, scaling=scaling, **kw)

    reg_name = f"cap_dir1_{short_name}"
    AttentionInterface.register(reg_name, cap_attn)

    t0 = time.time()
    m = AutoModelForCausalLM.from_pretrained(
        model_name, dtype=torch.float32, attn_implementation=reg_name, local_files_only=bool(os.environ.get("HF_HUB_OFFLINE"))
    ).eval()
    rp = getattr(m.config, "rope_parameters", None) or {}
    theta = float(rp.get("rope_theta", getattr(m.config, "rope_theta", 1e6)) if isinstance(rp, dict) else 1e6)
    m.model(input_ids=torch.tensor([ids], dtype=torch.long))
    elapsed = time.time() - t0

    L = len(store["K"])
    K_all = np.stack([store["K"][l] for l in range(L)])
    V_all = np.stack([store["V"][l] for l in range(L)])
    Q_all = np.stack([store["Q"][l] for l in range(L)])
    print(f"[extract] Done {model_name} in {elapsed:.1f}s: K={K_all.shape}", flush=True)
    np.savez(
        cache_path,
        K=K_all, V=V_all, Q=Q_all, q_pos=q_pos_arr,
        ids=np.array(ids, dtype=np.int32),
        scaling=np.array(meta["scaling"], dtype=np.float64),
        theta=np.array(theta, dtype=np.float64),
    )
    del m
    return cache_path


# =============================================================================
# Part 2: Exact Mathematical Bounds (Bennett-Chebyshev CGF, Spectral Ellipsoids)
# =============================================================================

def logaddexp_scalar(a: float, b: float) -> float:
    if a == -math.inf:
        return b
    if b == -math.inf:
        return a
    m = a if a > b else b
    return m + math.log(math.exp(a - m) + math.exp(b - m))


def bennett_cgf_bounds(sigma2: float, ell: float, u: float, m: int) -> Tuple[float, float]:
    """EXACT sharp two-point extremal CGF bounds for mean 0, variance sigma2, support [ell, u], size m."""
    if m <= 1 or sigma2 <= 1e-24 or u <= 1e-15 or ell >= -1e-15:
        return 0.0, 0.0
    sigma = math.sqrt(sigma2)
    sam = math.sqrt(m - 1.0) * sigma
    u_c = min(u, sam)
    ell_c = max(ell, -sam)
    if u_c <= 1e-15 or ell_c >= -1e-15:
        return 0.0, 0.0
    s2 = min(sigma2, -ell_c * u_c)
    if s2 <= 1e-24:
        return 0.0, 0.0

    u2 = u_c * u_c
    du = u2 + s2
    kp = logaddexp_scalar(math.log(u2 / du) - (s2 / u_c), math.log(s2 / du) + u_c)

    b = -ell_c
    b2 = b * b
    db = b2 + s2
    km = max(0.0, logaddexp_scalar(math.log(b2 / db) + (s2 / b), math.log(s2 / db) - b))
    if km > kp:
        km = kp
    return km, kp


def bennett_cgf_bounds_vec(sigma2: np.ndarray, ell: np.ndarray, u: np.ndarray, m: int) -> Tuple[np.ndarray, np.ndarray]:
    sigma2 = np.maximum(sigma2, 0.0)
    sigma = np.sqrt(sigma2)
    sam = math.sqrt(max(m - 1, 0)) * sigma
    u_c = np.minimum(np.maximum(u, 0.0), sam)
    ell_c = np.maximum(np.minimum(ell, 0.0), -sam)

    valid = (m > 1) & (sigma2 > 1e-24) & (u_c > 1e-15) & (ell_c < -1e-15)
    kp = np.zeros_like(sigma2, dtype=np.float64)
    km = np.zeros_like(sigma2, dtype=np.float64)
    if not np.any(valid):
        return km, kp

    s2 = np.minimum(sigma2[valid], -ell_c[valid] * u_c[valid])
    uv = u_c[valid]
    bv = -ell_c[valid]

    u2 = uv * uv
    du = u2 + s2
    kp_v = np.logaddexp(np.log(u2 / du) - s2 / uv, np.log(s2 / du) + uv)

    b2 = bv * bv
    db = b2 + s2
    km_v = np.minimum(np.maximum(0.0, np.logaddexp(np.log(b2 / db) + s2 / bv, np.log(s2 / db) - bv)), kp_v)

    kp[valid] = kp_v
    km[valid] = km_v
    return km, kp


def phi2_scalar(x: float) -> float:
    if abs(x) < 1e-5:
        return 0.5 + x / 6.0 + x * x / 24.0
    if x > 500.0:
        return math.exp(500.0)
    return math.expm1(x) / (x * x) - 1.0 / x


def xi_scalar(x: float) -> float:
    if abs(x) < 1e-5:
        return 0.5 * x * x + x * x * x / 6.0
    if x > 500.0:
        return math.exp(500.0)
    return max(0.0, math.expm1(x) - x)


def solve_diag_mtee(Y: np.ndarray, n_iters: int = 25) -> np.ndarray:
    m, r = Y.shape
    Y2 = Y * Y
    p = np.full(m, 1.0 / m, dtype=np.float64)
    for it in range(n_iters):
        s = p @ Y2
        sqrt_s = np.sqrt(np.maximum(s, 1e-30))
        w = sqrt_s * float(sqrt_s.sum())
        quad = (Y2 / np.maximum(w, 1e-30)).sum(axis=1)
        j_star = int(np.argmax(quad))
        if float(quad[j_star]) <= 1.0 + 1e-6:
            break
        step = 2.0 / (it + 3.0)
        p *= (1.0 - step)
        p[j_star] += step
    s = p @ Y2
    sqrt_s = np.sqrt(np.maximum(s, 1e-30))
    w = sqrt_s * float(sqrt_s.sum())
    quad = (Y2 / np.maximum(w, 1e-30)).sum(axis=1)
    scale = float(np.max(quad)) * (1.0 + 1e-12)
    return w * max(scale, 1.0)


# =============================================================================
# Part 3: Hierarchical Tree Construction (Unscattered Physical KV via index perm)
# =============================================================================

@dataclass
class FMMNode:
    node_id: int
    indices: np.ndarray
    m: int
    is_leaf: bool
    left: Optional[int]
    right: Optional[int]

    k_mean: np.ndarray
    k_min: np.ndarray
    k_max: np.ndarray
    k_raw_min: np.ndarray
    k_raw_max: np.ndarray
    pmag: np.ndarray
    Sigma: np.ndarray
    U: np.ndarray
    eigvals: np.ndarray
    sqrt_eigvals: np.ndarray
    pca_min: np.ndarray
    pca_max: np.ndarray

    R_ball: float
    R_sqrt: float
    R_mahal: float
    w_mtee: np.ndarray
    pca_tail_r: Dict[int, float]

    v_mean: np.ndarray
    Sigma_vk: np.ndarray
    sigma_v: float
    R_v: float
    r_orth: float = 0.0
    ols_res: Optional[np.ndarray] = None  # cached OLS residual matrix on leaves for oracle


def build_node_summary(
    node_id: int,
    indices: np.ndarray,
    K: np.ndarray,
    V: np.ndarray,
    is_leaf: bool,
    left: Optional[int],
    right: Optional[int],
    compute_mtee: bool = False,
    cache_leaf_res: bool = False,
) -> FMMNode:
    Kc = K[indices]
    Vc = V[indices]
    m, d = Kc.shape
    h = d // 2

    k_mean = Kc.mean(axis=0)
    Kt = Kc - k_mean
    v_mean = Vc.mean(axis=0)
    Vt = Vc - v_mean

    k_min = Kt.min(axis=0)
    k_max = Kt.max(axis=0)
    k_raw_min = k_min + k_mean
    k_raw_max = k_max + k_mean
    pmag = np.sqrt(Kc[:, :h] ** 2 + Kc[:, h:] ** 2).max(axis=0)

    Sigma = (Kt.T @ Kt) / max(m, 1)
    Sigma_vk = (Vt.T @ Kt) / max(m, 1)
    ols_res = None

    if m > 1:
        if m > d:
            ew, ev = np.linalg.eigh(Sigma)
            ew = ew[::-1]
            ev = ev[:, ::-1]
            tol = max(float(ew[0]) * 1e-12, 1e-24) if ew[0] > 0 else 1e-24
            rank = int(np.sum(ew > tol))
            U = ev[:, :rank].copy()
            eigvals = ew[:rank].copy()
            if is_leaf and cache_leaf_res:
                if rank > 0:
                    Uk = (Kt @ U) / np.sqrt(m * eigvals)[None, :]
                    ols_res = Vt - Uk @ (Uk.T @ Vt)
                else:
                    ols_res = Vt.copy()
        else:
            # Fast exact Gram eigendecomposition when m <= d (5x faster than m x d SVD for d=128)
            G = (Kt @ Kt.T) / m
            ew, Uk_all = np.linalg.eigh(G)
            ew = ew[::-1]
            Uk_all = Uk_all[:, ::-1]
            tol = max(float(ew[0]) * 1e-12, 1e-24) if len(ew) > 0 and ew[0] > 0 else 1e-24
            rank = int(np.sum(ew > tol))
            eigvals = ew[:rank].copy()
            if rank > 0:
                Uk = Uk_all[:, :rank]
                U = (Kt.T @ Uk) / np.sqrt(m * eigvals)[None, :]
                if is_leaf and cache_leaf_res:
                    ols_res = Vt - Uk @ (Uk.T @ Vt)
            else:
                U = np.zeros((d, 0), dtype=np.float64)
                if is_leaf and cache_leaf_res:
                    ols_res = Vt.copy()

        if rank > 0:
            sqrt_eigvals = np.sqrt(eigvals)
            Y = Kt @ U
            Y2 = Y * Y
            pca_min = Y.min(axis=0)
            pca_max = Y.max(axis=0)
            R_ball = float(np.sqrt(np.max(Y2.sum(axis=1)))) * (1.0 + 1e-12)
            R_sqrt = float(np.sqrt(np.max((Y2 / sqrt_eigvals[None, :]).sum(axis=1)))) * (1.0 + 1e-12)
            R_mahal = float(np.sqrt(np.max((Y2 / eigvals[None, :]).sum(axis=1)))) * (1.0 + 1e-12)
            w_mtee = solve_diag_mtee(Y) if (compute_mtee and is_leaf) else sqrt_eigvals * (R_sqrt ** 2)
            pca_tail_r = {}
            for r0 in (4, 8, 16):
                if r0 < rank:
                    pca_tail_r[r0] = float(np.sqrt(np.max(Y2[:, r0:].sum(axis=1)))) * (1.0 + 1e-12)
        else:
            sqrt_eigvals = np.zeros((0,), dtype=np.float64)
            pca_min = np.zeros((0,), dtype=np.float64)
            pca_max = np.zeros((0,), dtype=np.float64)
            R_ball = R_sqrt = R_mahal = 0.0
            w_mtee = np.zeros((0,), dtype=np.float64)
            pca_tail_r = {}

        if rank > 0:
            Kt_orth = Kt - (Kt @ U) @ U.T
            r_orth = float(np.sqrt(np.max(np.sum(Kt_orth * Kt_orth, axis=1))))
        else:
            r_orth = float(np.sqrt(np.max(np.sum(Kt * Kt, axis=1))))

        if m > Vc.shape[1]:
            ev_v = np.linalg.eigvalsh((Vt.T @ Vt) / m)
            sigma_v = math.sqrt(max(float(ev_v[-1]), 0.0))
        else:
            ev_v = np.linalg.eigvalsh((Vt @ Vt.T) / m)
            sigma_v = math.sqrt(max(float(ev_v[-1]), 0.0))
        R_v = float(np.sqrt(np.max(np.sum(Vt * Vt, axis=1))))
    else:
        U = np.zeros((d, 0), dtype=np.float64)
        eigvals = np.zeros((0,), dtype=np.float64)
        sqrt_eigvals = np.zeros((0,), dtype=np.float64)
        pca_min = np.zeros((0,), dtype=np.float64)
        pca_max = np.zeros((0,), dtype=np.float64)
        R_ball = R_sqrt = R_mahal = 0.0
        w_mtee = np.zeros((0,), dtype=np.float64)
        pca_tail_r = {}
        r_orth = 0.0
        sigma_v = R_v = 0.0
        if is_leaf and cache_leaf_res:
            ols_res = np.zeros_like(Vt)

    return FMMNode(
        node_id=node_id, indices=indices, m=m, is_leaf=is_leaf, left=left, right=right,
        k_mean=k_mean, k_min=k_min, k_max=k_max, k_raw_min=k_raw_min, k_raw_max=k_raw_max,
        pmag=pmag, Sigma=Sigma, U=U, eigvals=eigvals, sqrt_eigvals=sqrt_eigvals,
        pca_min=pca_min, pca_max=pca_max, R_ball=R_ball, R_sqrt=R_sqrt, R_mahal=R_mahal,
        w_mtee=w_mtee, pca_tail_r=pca_tail_r, v_mean=v_mean, Sigma_vk=Sigma_vk,
        sigma_v=sigma_v, R_v=R_v, r_orth=r_orth, ols_res=ols_res,
    )


def _kmeans_2split(X: np.ndarray, spherical: bool = False, n_iters: int = 12) -> Tuple[np.ndarray, np.ndarray]:
    m = X.shape[0]
    if spherical:
        norms = np.linalg.norm(X, axis=1, keepdims=True)
        Z = X / np.maximum(norms, 1e-12)
    else:
        Z = X

    Zc = Z - Z.mean(axis=0, keepdims=True)
    v = Zc[0].copy()
    if np.linalg.norm(v) < 1e-12:
        v = np.ones(Z.shape[1], dtype=np.float64)
    for _ in range(6):
        vn = Zc.T @ (Zc @ v)
        nrm = np.linalg.norm(vn)
        if nrm < 1e-12:
            break
        v = vn / nrm
    proj = Zc @ v
    c0 = Z[int(np.argmin(proj))].copy()
    c1 = Z[int(np.argmax(proj))].copy()

    labels = np.zeros(m, dtype=np.int32)
    for it in range(n_iters):
        if spherical:
            new_labels = ((Z @ c1) > (Z @ c0)).astype(np.int32)
        else:
            d0 = np.sum((Z - c0) ** 2, axis=1)
            d1 = np.sum((Z - c1) ** 2, axis=1)
            new_labels = (d1 < d0).astype(np.int32)
        if it > 0 and np.array_equal(new_labels, labels):
            break
        labels = new_labels
        m0 = labels == 0
        m1 = ~m0
        if not np.any(m0) or not np.any(m1):
            break
        c0 = Z[m0].mean(axis=0)
        c1 = Z[m1].mean(axis=0)
        if spherical:
            c0 /= max(float(np.linalg.norm(c0)), 1e-12)
            c1 /= max(float(np.linalg.norm(c1)), 1e-12)

    left_mask = labels == 0
    if not np.any(left_mask) or np.all(left_mask):
        order = np.argsort(proj)
        half = m // 2
        return order[:half], order[half:]
    return np.where(left_mask)[0], np.where(~left_mask)[0]


def build_tree(
    K: np.ndarray,
    V: np.ndarray,
    mode: str,
    b_leaf: int = B_GPU,
    K_cluster: Optional[np.ndarray] = None,
    compute_mtee: bool = False,
    cache_leaf_res: bool = False,
) -> List[FMMNode]:
    n = K.shape[0]
    Kf = np.asarray(K, dtype=np.float64)
    Vf = np.asarray(V, dtype=np.float64)
    Kcl = Kf if K_cluster is None else np.asarray(K_cluster, dtype=np.float64)

    nodes: List[FMMNode] = []

    def _build(indices: np.ndarray, depth: int = 0) -> int:
        nid = len(nodes)
        nodes.append(None)  # type: ignore
        m = len(indices)
        if m <= b_leaf:
            nodes[nid] = build_node_summary(
                nid, indices, Kf, Vf, True, None, None,
                compute_mtee=compute_mtee, cache_leaf_res=cache_leaf_res,
            )
            return nid

        if mode == "time":
            mid = m // 2
            l_idx, r_idx = indices[:mid], indices[mid:]
        elif mode in ("pca_bisect", "q_weighted_pca") or depth >= 20:
            X = Kcl[indices]
            Xc = X - X.mean(axis=0, keepdims=True)
            _, eigvecs = np.linalg.eigh(Xc.T @ Xc)
            order = np.argsort(Xc @ eigvecs[:, -1])
            mid = m // 2
            l_idx, r_idx = indices[order[:mid]], indices[order[mid:]]
        elif mode == "kmeans_euc":
            li, ri = _kmeans_2split(Kcl[indices], spherical=False)
            l_idx, r_idx = indices[li], indices[ri]
        elif mode == "kmeans_sph":
            li, ri = _kmeans_2split(Kcl[indices], spherical=True)
            l_idx, r_idx = indices[li], indices[ri]
        else:
            raise ValueError(f"Unknown mode: {mode}")

        lid = _build(l_idx, depth + 1)
        rid = _build(r_idx, depth + 1)
        nodes[nid] = build_node_summary(
            nid, indices, Kf, Vf, False, lid, rid,
            compute_mtee=False, cache_leaf_res=False,
        )
        return nid

    _build(np.arange(n, dtype=np.int64), 0)
    return nodes


# =============================================================================
# Part 4: Certified Score Envelopes for a Node & Query Batch
# =============================================================================

def eval_node_score_bounds(node: FMMNode, Q: np.ndarray) -> Dict[str, Tuple[np.ndarray, np.ndarray]]:
    nq, d = Q.shape
    h = d // 2
    if node.m <= 1 or node.U.shape[1] == 0:
        z = np.zeros(nq, dtype=np.float64)
        out = {k: (z, z) for k in ("coord_box", "rope_best", "euclid_ball", "mahal_ell", "sqrt_ell", "mtee_diag", "pca_box", "pca_hybrid", "samuelson", "best_cert")}
        out["sigma2"] = (z, z)
        return out

    qp = np.maximum(Q, 0.0)
    qn = np.maximum(-Q, 0.0)
    u_cbox = qp @ node.k_max - qn @ node.k_min
    l_cbox = qp @ node.k_min - qn @ node.k_max

    qm = np.sqrt(Q[:, :h] ** 2 + Q[:, h:] ** 2)
    bx_u = (
        qp[:, :h] * node.k_raw_max[:h] - qn[:, :h] * node.k_raw_min[:h]
        + qp[:, h:] * node.k_raw_max[h:] - qn[:, h:] * node.k_raw_min[h:]
    )
    bx_l = (
        qp[:, :h] * node.k_raw_min[:h] - qn[:, :h] * node.k_raw_max[:h]
        + qp[:, h:] * node.k_raw_min[h:] - qn[:, h:] * node.k_raw_max[h:]
    )
    pm = qm * node.pmag[None, :]
    q_kmean = Q @ node.k_mean
    u_rope = np.minimum(bx_u, pm).sum(axis=1) - q_kmean
    l_rope = np.maximum(bx_l, -pm).sum(axis=1) - q_kmean

    Z = Q @ node.U
    Z2 = Z * Z
    sigma2 = Z2 @ node.eigvals
    sigma = np.sqrt(np.maximum(sigma2, 0.0))

    sam = math.sqrt(node.m - 1.0) * sigma
    r_ball = node.R_ball * np.sqrt(np.maximum(Z2.sum(axis=1), 0.0))
    r_mahal = node.R_mahal * sigma
    r_sqrt = node.R_sqrt * np.sqrt(np.maximum(Z2 @ node.sqrt_eigvals, 0.0))
    r_mtee = np.sqrt(np.maximum(Z2 @ node.w_mtee, 0.0))

    Zp = np.maximum(Z, 0.0)
    Zn = np.maximum(-Z, 0.0)
    u_pbox = Zp @ node.pca_max - Zn @ node.pca_min
    l_pbox = Zp @ node.pca_min - Zn @ node.pca_max

    u_phyb = u_pbox.copy()
    l_phyb = l_pbox.copy()
    for r0, r_tail in node.pca_tail_r.items():
        tail_q = np.sqrt(np.maximum(Z2[:, r0:].sum(axis=1), 0.0)) * r_tail
        u_try = (Zp[:, :r0] @ node.pca_max[:r0] - Zn[:, :r0] @ node.pca_min[:r0]) + tail_q
        l_try = (Zp[:, :r0] @ node.pca_min[:r0] - Zn[:, :r0] @ node.pca_max[:r0]) - tail_q
        u_phyb = np.minimum(u_phyb, u_try)
        l_phyb = np.maximum(l_phyb, l_try)

    u_best = np.maximum(np.minimum.reduce([u_cbox, u_rope, r_ball, r_mahal, r_sqrt, r_mtee, u_pbox, u_phyb, sam]), 0.0)
    l_best = np.minimum(np.maximum.reduce([l_cbox, l_rope, -r_ball, -r_mahal, -r_sqrt, -r_mtee, l_pbox, l_phyb, -sam]), 0.0)

    return {
        "coord_box": (l_cbox, u_cbox),
        "rope_best": (l_rope, u_rope),
        "euclid_ball": (-r_ball, r_ball),
        "mahal_ell": (-r_mahal, r_mahal),
        "sqrt_ell": (-r_sqrt, r_sqrt),
        "mtee_diag": (-r_mtee, r_mtee),
        "pca_box": (l_pbox, u_pbox),
        "pca_hybrid": (l_phyb, u_phyb),
        "samuelson": (-sam, sam),
        "best_cert": (l_best, u_best),
        "sigma2": (sigma2, sigma2),
    }


def eval_node_single_query_cert(
    node: FMMNode,
    q: np.ndarray,
    qp: np.ndarray,
    qn: np.ndarray,
    qm: np.ndarray,
    K: Optional[np.ndarray] = None,
    oracle_tight_score: bool = False,
) -> Tuple[float, float, np.ndarray, float, np.ndarray, float]:
    """Return (psi_minus, psi_plus, mu_best, e_best, v_mean, e0) for one node and one query."""
    m = node.m
    s_mean = float(q @ node.k_mean)
    if m == 1:
        return s_mean, s_mean, node.v_mean, 0.0, node.v_mean, 0.0

    Z = q @ node.U if node.U.shape[1] > 0 else np.zeros(0, dtype=np.float64)
    Z2 = Z * Z
    # Exact full-space variance (never drops any positive covariance eigendirection!)
    sigma2 = max(0.0, float(q @ (node.Sigma @ q)))
    sigma = math.sqrt(sigma2)
    orth_cap = math.sqrt(max(0.0, float(q @ q) - float(Z2.sum()))) * node.r_orth

    if oracle_tight_score:
        assert K is not None
        st = (K[node.indices] - node.k_mean) @ q
        u = max(0.0, float(st.max()))
        ell = min(0.0, float(st.min()))
    else:
        h = len(qm)
        u_cbox = float(qp @ node.k_max - qn @ node.k_min)
        l_cbox = float(qp @ node.k_min - qn @ node.k_max)

        bx_u = qp[:h] * node.k_raw_max[:h] - qn[:h] * node.k_raw_min[:h] + qp[h:] * node.k_raw_max[h:] - qn[h:] * node.k_raw_min[h:]
        bx_l = qp[:h] * node.k_raw_min[:h] - qn[:h] * node.k_raw_max[:h] + qp[h:] * node.k_raw_min[h:] - qn[h:] * node.k_raw_max[h:]
        pm = qm * node.pmag
        u_rope = float(np.minimum(bx_u, pm).sum()) - s_mean
        l_rope = float(np.maximum(bx_l, -pm).sum()) - s_mean

        sam = math.sqrt(m - 1.0) * sigma
        r_ball = node.R_ball * math.sqrt(max(float(Z2.sum()), 0.0)) + orth_cap
        r_mahal = node.R_mahal * math.sqrt(max(float(Z2 @ node.eigvals), 0.0)) + orth_cap if len(Z) > 0 else orth_cap
        r_sqrt = (node.R_sqrt * math.sqrt(max(float(Z2 @ node.sqrt_eigvals), 0.0)) if len(Z) > 0 else 0.0) + orth_cap
        r_mtee = (math.sqrt(max(float(Z2 @ node.w_mtee), 0.0)) if len(Z) > 0 else 0.0) + orth_cap
        Zp = np.maximum(Z, 0.0)
        Zn = np.maximum(-Z, 0.0)
        u_pbox = (float(Zp @ node.pca_max - Zn @ node.pca_min) if len(Z) > 0 else 0.0) + orth_cap
        l_pbox = (float(Zp @ node.pca_min - Zn @ node.pca_max) if len(Z) > 0 else 0.0) - orth_cap

        u_phyb, l_phyb = u_pbox, l_pbox
        for r0, r_tail in node.pca_tail_r.items():
            tq = math.sqrt(max(float(Z2[r0:].sum()), 0.0)) * r_tail + orth_cap
            u_try = float(Zp[:r0] @ node.pca_max[:r0] - Zn[:r0] @ node.pca_min[:r0]) + tq
            l_try = float(Zp[:r0] @ node.pca_min[:r0] - Zn[:r0] @ node.pca_max[:r0]) - tq
            if u_try < u_phyb:
                u_phyb = u_try
            if l_try > l_phyb:
                l_phyb = l_try

        u = max(0.0, min(u_cbox, u_rope, sam, r_ball, r_mahal, r_sqrt, r_mtee, u_pbox, u_phyb))
        ell = min(0.0, max(l_cbox, l_rope, -sam, -r_ball, -r_mahal, -r_sqrt, -r_mtee, l_pbox, l_phyb))

    km, kp = bennett_cgf_bounds(sigma2, ell, u, m)
    _, kp2 = bennett_cgf_bounds(4.0 * sigma2, 2.0 * ell, 2.0 * u, m)

    log_m = math.log(m)
    psi_minus = log_m + s_mean + km
    psi_plus = log_m + s_mean + kp

    delta = u - ell
    exp_arg = min(kp2 - 2.0 * km, 500.0)
    chi2_cgf = max(0.0, math.expm1(exp_arg))
    chi2_kant = math.sinh(min(delta * 0.5, 250.0)) ** 2
    chi2_ub = min(chi2_cgf, chi2_kant, float(m - 1))

    e0 = min(node.R_v, node.sigma_v * math.sqrt(chi2_ub))

    em = math.exp(-km)
    ep = math.exp(-kp)
    alpha = 0.5 * (em + ep)
    vkq = node.Sigma_vk @ q
    mu1 = node.v_mean + alpha * vkq

    xi_max = max(xi_scalar(ell), xi_scalar(u))
    ekm_m1 = math.expm1(km)
    v_xi_small = phi2_scalar(u) * xi_max * sigma2 - ekm_m1 * ekm_m1
    v_xi_large = math.exp(min(kp2, 500.0)) - math.exp(min(2.0 * km, 500.0)) + sigma2
    v_xi_pop = 0.25 * xi_max * xi_max
    v_xi_ub = max(0.0, min(v_xi_small, v_xi_large, v_xi_pop))

    e1 = 0.5 * (em - ep) * float(np.linalg.norm(vkq)) + node.sigma_v * em * math.sqrt(v_xi_ub)

    if e1 < e0:
        return psi_minus, psi_plus, mu1, e1, node.v_mean, e0
    return psi_minus, psi_plus, node.v_mean, e0, node.v_mean, e0


# =============================================================================
# Part 5: Fast Vectorized Certified Best-First Log-Semiring FMM Frontier
# =============================================================================

def run_certified_fmm_both_modes(
    nodes: List[FMMNode],
    K_tree: np.ndarray,
    V_tree: np.ndarray,
    q: np.ndarray,
    eps_desc: List[float],          # e.g. [0.10, 0.05, 0.01]
    mode: str = "closure",          # "prune" or "closure"
    oracle_tight_score: bool = False,
    K_fringe: Optional[np.ndarray] = None,
    V_fringe: Optional[np.ndarray] = None,
) -> Dict[str, Dict[float, Dict]]:
    """
    ONE incremental best-first certified traversal capturing snapshots for BOTH
    'abs' (total_eta <= eps) AND 'rel' (total_eta <= eps/(1+eps) * ||O_hat||_2) simultaneously!
    Uses vectorized NumPy over the active frontier (at most n/b <= 128 slots) for ~50x CPU speed.
    """
    n_tree = K_tree.shape[0]
    d = len(q)
    h = d // 2
    d_v = V_tree.shape[1]

    qp = np.maximum(q, 0.0)
    qn = np.maximum(-q, 0.0)
    qm = np.sqrt(q[:h] ** 2 + q[h:] ** 2)

    has_fringe = K_fringe is not None and len(K_fringe) > 0
    if has_fringe:
        sf = K_fringe @ q
        sfm = float(sf.max())
        wf = np.exp(sf - sfm)
        zf = float(wf.sum())
        fringe_psi = sfm + math.log(zf)
        fringe_mu = (wf @ V_fringe) / zf
    else:
        fringe_psi = -math.inf
        fringe_mu = np.zeros(d_v, dtype=np.float64)

    # Active frontier arrays (dynamically sized up to max_leaves)
    cap = len(nodes) + 2
    f_nid = np.empty(cap, dtype=np.int64)
    f_exact = np.zeros(cap, dtype=bool)
    f_psim = np.empty(cap, dtype=np.float64)
    f_psip = np.empty(cap, dtype=np.float64)
    f_mu = np.empty((cap, d_v), dtype=np.float64)
    f_ecl = np.empty(cap, dtype=np.float64)
    f_vmean = np.empty((cap, d_v), dtype=np.float64)
    f_e0 = np.empty(cap, dtype=np.float64)
    flen = 0

    internal_evals = 0
    opened_tokens = 0
    opened_leaf_ids: List[int] = []

    def push_node(nid: int, slot: int):
        nonlocal internal_evals
        nd = nodes[nid]
        internal_evals += 1
        pm, pp, mcl, ecl, vm, e0 = eval_node_single_query_cert(
            nd, q, qp, qn, qm, K=K_tree if oracle_tight_score else None, oracle_tight_score=oracle_tight_score
        )
        f_nid[slot] = nid
        f_exact[slot] = False
        f_psim[slot] = pm
        f_psip[slot] = pp
        f_mu[slot] = mcl
        f_ecl[slot] = ecl
        f_vmean[slot] = vm
        f_e0[slot] = e0

    push_node(0, 0)
    flen = 1

    snaps = {"abs": {}, "rel": {}}
    rem_abs = list(eps_desc)
    rem_rel = list(eps_desc)

    while True:
        psim = f_psim[:flen]
        psip = f_psip[:flen]
        ex = f_exact[:flen]
        mu = f_mu[:flen]
        ecl = f_ecl[:flen]
        vm = f_vmean[:flen]
        e0 = f_e0[:flen]

        max_pm = float(psim.max())
        if has_fringe and fringe_psi > max_pm:
            max_pm = fringe_psi

        zm = np.exp(psim - max_pm)
        zf_s = math.exp(fringe_psi - max_pm) if has_fringe else 0.0
        Z_minus = float(zm.sum()) + zf_s

        diff = psip - max_pm
        over = diff > 500.0
        zp = np.where(over, 0.0, np.exp(np.minimum(diff, 500.0)))
        A = np.maximum(Z_minus - zm, 0.0)

        all_unopened_prune = False
        if mode == "prune":
            zh = np.where(ex, zm, 0.0)
            Z_hat = float(zh.sum()) + zf_s
            if Z_hat <= 0.0:
                all_unopened_prune = True
                Z_hat = float(zm.sum())
                O_hat = (zm @ vm) / Z_hat
            else:
                N_hat = zh @ mu + (zf_s * fringe_mu if has_fringe else 0.0)
                O_hat = N_hat / Z_hat
        else:
            denom = 2.0 * A + zm + zp
            zh_norm = np.where(denom > 0.0, (zm * (A + zp) + zp * (A + zm)) / np.maximum(denom, 1e-300), zm)
            zh_over = np.where(A > 0.0, zm + A, zm)
            zh = np.where(ex, zm, np.where(over, zh_over, zh_norm))
            Z_hat = float(zh.sum()) + zf_s
            N_hat = zh @ mu + (zf_s * fringe_mu if has_fringe else 0.0)
            O_hat = N_hat / Z_hat

        pi_plus = np.where(over, 1.0, np.where((A + zp) > 0.0, zp / np.maximum(A + zp, 1e-300), 1.0))
        d_z = zp - zm
        dpi_mm = np.where(over, 1.0, np.where((2.0 * Z_minus + d_z) > 0.0, d_z / np.maximum(2.0 * Z_minus + d_z, 1e-300), 1.0))

        if mode == "prune":
            if all_unopened_prune:
                etas = np.where(ex, 0.0, 1e9)
            else:
                dist_v = np.linalg.norm(vm - O_hat[None, :], axis=1) + e0
                etas = np.where(ex, 0.0, pi_plus * dist_v)
        else:
            dist_mu = np.linalg.norm(mu - O_hat[None, :], axis=1)
            etas = np.where(ex, 0.0, dpi_mm * dist_mu + pi_plus * ecl)

        total_eta = float(etas.sum())
        o_norm = float(np.linalg.norm(O_hat))

        # Check all non-exact nodes
        non_ex = ~ex
        if np.any(non_ex):
            best_slot = int(np.argmax(np.where(non_ex, etas, -1.0)))
            best_eta = float(etas[best_slot])
        else:
            best_slot = -1
            best_eta = 0.0

        while rem_abs:
            eps = rem_abs[0]
            if total_eta <= eps or best_slot < 0:
                snaps["abs"][eps] = {
                    "O_hat": O_hat.copy(),
                    "cert_eta": total_eta,
                    "opened_tokens": opened_tokens,
                    "opened_frac": opened_tokens / n_tree,
                    "opened_leaf_ids": list(opened_leaf_ids),
                    "internal_evals": internal_evals,
                    "frontier_size": flen,
                }
                rem_abs.pop(0)
            else:
                break

        while rem_rel:
            eps = rem_rel[0]
            eps_eff = (eps / (1.0 + eps)) * o_norm
            if total_eta <= eps_eff or best_slot < 0:
                snaps["rel"][eps] = {
                    "O_hat": O_hat.copy(),
                    "cert_eta": total_eta,
                    "opened_tokens": opened_tokens,
                    "opened_frac": opened_tokens / n_tree,
                    "opened_leaf_ids": list(opened_leaf_ids),
                    "internal_evals": internal_evals,
                    "frontier_size": flen,
                }
                rem_rel.pop(0)
            else:
                break

        if (not rem_abs and not rem_rel) or best_slot < 0 or best_eta <= 0.0:
            break

        nid = int(f_nid[best_slot])
        nd = nodes[nid]
        if nd.is_leaf:
            s = K_tree[nd.indices] @ q
            sm = float(s.max())
            w = np.exp(s - sm)
            zs = float(w.sum())
            psi_ex = sm + math.log(zs)
            mu_ex = (w @ V_tree[nd.indices]) / zs
            opened_tokens += nd.m
            opened_leaf_ids.append(nid)
            f_exact[best_slot] = True
            f_psim[best_slot] = psi_ex
            f_psip[best_slot] = psi_ex
            f_mu[best_slot] = mu_ex
            f_ecl[best_slot] = 0.0
            f_e0[best_slot] = 0.0
        else:
            assert nd.left is not None and nd.right is not None
            push_node(nd.left, best_slot)
            push_node(nd.right, flen)
            flen += 1

    return snaps


# =============================================================================
# Part 6: Oracle Lower Bounds on a Given Tree (Both abs & rel simultaneously)
# =============================================================================

def eval_tree_oracles_both(
    nodes: List[FMMNode],
    K_tree: np.ndarray,
    V_tree: np.ndarray,
    Q_grp: np.ndarray,
    eps_list: List[float],
    K_fringe: Optional[np.ndarray] = None,
    V_fringe: Optional[np.ndarray] = None,
) -> Dict[str, Dict]:
    n_tree = K_tree.shape[0]
    g = Q_grp.shape[0]
    leaves = [nd for nd in nodes if nd.is_leaf]
    n_leaves = len(leaves)
    leaf_sizes = np.array([nd.m for nd in leaves], dtype=np.float64)

    has_fringe = K_fringe is not None and len(K_fringe) > 0
    K_full = np.concatenate([K_tree, K_fringe], axis=0) if has_fringe else K_tree
    V_full = np.concatenate([V_tree, V_fringe], axis=0) if has_fringe else V_tree

    S = Q_grp @ K_full.T
    W = np.exp(S - S.max(axis=1, keepdims=True))
    P_full = W / W.sum(axis=1, keepdims=True)
    O_true = P_full @ V_full
    O_norms = np.linalg.norm(O_true, axis=1)

    P = P_full[:, :n_tree]
    fringe_mass = P_full[:, n_tree:].sum(axis=1) if has_fringe else np.zeros(g, dtype=np.float64)
    fringe_num = (P_full[:, n_tree:] @ V_fringe) if has_fringe else np.zeros((g, V_tree.shape[1]), dtype=np.float64)

    pi_L = np.zeros((g, n_leaves), dtype=np.float64)
    num_L = np.zeros((g, n_leaves, V_tree.shape[1]), dtype=np.float64)
    err_drop = np.zeros((g, n_leaves), dtype=np.float64)
    me_vec = np.zeros((g, n_leaves, V_tree.shape[1]), dtype=np.float64)
    ae_vec = np.zeros((g, n_leaves, V_tree.shape[1]), dtype=np.float64)

    for li, nd in enumerate(leaves):
        idx = nd.indices
        p_sub = P[:, idx]
        mass = p_sub.sum(axis=1)
        pi_L[:, li] = mass
        nt = p_sub @ V_tree[idx]
        num_L[:, li] = nt
        err_drop[:, li] = np.linalg.norm(nt - mass[:, None] * O_true, axis=1)
        me_vec[:, li] = mass[:, None] * nd.v_mean[None, :] - nt
        assert nd.ols_res is not None
        ae_vec[:, li] = p_sub @ nd.ols_res

    err_mean = np.linalg.norm(me_vec, axis=2)
    err_aff = np.linalg.norm(ae_vec, axis=2)

    out: Dict[str, Dict] = {"abs": {}, "rel": {}}
    for rel_mode in (False, True):
        rtag = "rel" if rel_mode else "abs"
        for eps in eps_list:
            targets = (eps * O_norms) if rel_mode else np.full(g, eps, dtype=np.float64)
            sel_mass = np.zeros((g, n_leaves), dtype=bool)
            sel_drop = np.zeros((g, n_leaves), dtype=bool)
            sel_mean = np.zeros((g, n_leaves), dtype=bool)
            sel_aff = np.zeros((g, n_leaves), dtype=bool)

            for h in range(g):
                rem_mass = float(pi_L[h].sum())
                for li in np.argsort(-pi_L[h]):
                    if rem_mass <= eps:
                        break
                    sel_mass[h, li] = True
                    rem_mass -= pi_L[h, li]

                kz = float(fringe_mass[h])
                kn = fringe_num[h].copy()
                for li in np.argsort(-err_drop[h]):
                    if kz > 0 and float(np.linalg.norm(kn / kz - O_true[h])) <= targets[h]:
                        break
                    sel_drop[h, li] = True
                    kz += pi_L[h, li]
                    kn += num_L[h, li]

                ce = me_vec[h].sum(axis=0).copy()
                for li in np.argsort(-err_mean[h]):
                    if float(np.linalg.norm(ce)) <= targets[h]:
                        break
                    sel_mean[h, li] = True
                    ce -= me_vec[h, li]

                cea = ae_vec[h].sum(axis=0).copy()
                for li in np.argsort(-err_aff[h]):
                    if float(np.linalg.norm(cea)) <= targets[h]:
                        break
                    sel_aff[h, li] = True
                    cea -= ae_vec[h, li]

            def summ(sel: np.ndarray) -> Tuple[float, float, float]:
                per_h = float(((sel * leaf_sizes[None, :]).sum(axis=1) / n_tree).mean())
                uni = float((sel.any(axis=0) * leaf_sizes).sum() / n_tree)
                uni4 = float((sel[:4].any(axis=0) * leaf_sizes).sum() / n_tree) if g >= 4 else uni
                return per_h, uni, uni4

            out[rtag][eps] = {
                "mass": summ(sel_mass),
                "drop": summ(sel_drop),
                "mean_cl": summ(sel_mean),
                "aff_cl": summ(sel_aff),
            }
    return out


# =============================================================================
# Part 7: Synthetic Low-Dimensional Control Test
# =============================================================================

def run_synthetic_control() -> Dict:
    print("\n" + "=" * 80)
    print("CONTROL TEST: Synthetic Low-Dimensional Manifold (d_int=3 embedded in R^64)")
    print("=" * 80, flush=True)
    rng = np.random.default_rng(42)
    d = 64
    d_int = 3
    U_emb, _ = np.linalg.qr(rng.standard_normal((d, d_int)))

    ctrl = {}
    for mode in ("time", "pca_bisect"):
        by_n = {}
        for n in RUNGS:
            Z_k = rng.standard_normal((n, d_int)) * 1.5
            K = Z_k @ U_emb.T + rng.standard_normal((n, d)) * 1e-4
            W_true = rng.standard_normal((d_int, d)) * 0.4
            V = np.tanh(Z_k) @ W_true + rng.standard_normal((n, d)) * 0.05
            Q = rng.standard_normal((8, d_int)) @ U_emb.T * 1.5 + rng.standard_normal((8, d)) * 1e-4

            nodes = build_tree(K, V, mode=mode, b_leaf=B_GPU)
            leaves = [nd for nd in nodes if nd.is_leaf]

            slacks = []
            for nd in leaves:
                bds = eval_node_score_bounds(nd, Q)
                s_true_max = ((K[nd.indices] - nd.k_mean) @ Q.T).max(axis=0)
                slacks.append(bds["best_cert"][1] - s_true_max)
            med_slack = float(np.median(np.concatenate(slacks)))

            opened, internal = [], []
            max_err, violations = 0.0, 0
            for qi in range(Q.shape[0]):
                q = Q[qi]
                s = K @ q
                w = np.exp(s - s.max())
                O_true = (w / w.sum()) @ V
                snaps = run_certified_fmm_both_modes(nodes, K, V, q, [0.05], mode="closure")
                res = snaps["abs"][0.05]
                err = float(np.linalg.norm(res["O_hat"] - O_true))
                max_err = max(max_err, err)
                if err > res["cert_eta"] + 1e-9 or err > 0.05 + 1e-9:
                    violations += 1
                opened.append(res["opened_frac"])
                internal.append(res["internal_evals"])
            by_n[n] = {
                "opened_frac": float(np.mean(opened)),
                "int_evals": float(np.mean(internal)),
                "med_slack": med_slack,
                "max_err": max_err,
                "violations": violations,
            }

        ns = np.array(RUNGS, dtype=np.float64)
        wt = np.array([by_n[n]["opened_frac"] * n for n in RUNGS])
        alpha_tok = float(np.polyfit(np.log(ns), np.log(np.maximum(wt, 1.0)), 1)[0])
        wtot = np.array([by_n[n]["opened_frac"] * n + by_n[n]["int_evals"] for n in RUNGS])
        alpha_tot = float(np.polyfit(np.log(ns), np.log(np.maximum(wtot, 1.0)), 1)[0])
        ctrl[mode] = {"by_n": by_n, "alpha_tok": alpha_tok, "alpha_tot": alpha_tot}
        print(f"  mode={mode:10s} | alpha(opened_tok)={alpha_tok:.3f} | alpha(tok+nodes)={alpha_tot:.3f}")
        for n in RUNGS:
            x = by_n[n]
            print(f"    n={n:4d}: opened={x['opened_frac']:6.2%}, int_evals={x['int_evals']:5.1f}, med_slack={x['med_slack']:6.3f} nats, max_err={x['max_err']:.5f}, viol={x['violations']}", flush=True)
    return ctrl


# =============================================================================
# Part 8: Real-LLM Comprehensive Experiments
# =============================================================================

def unrotate_rope(K: np.ndarray, theta: float) -> np.ndarray:
    n, d = K.shape
    h = d // 2
    inv_freq = theta ** (-np.arange(h, dtype=np.float64) / h)
    pos = np.arange(n, dtype=np.float64)[:, None]
    ang = pos * inv_freq[None, :]
    c, s = np.cos(ang), np.sin(ang)
    k1, k2 = K[:, :h], K[:, h:]
    out = np.empty((n, d), dtype=np.float64)
    out[:, :h] = k1 * c + k2 * s
    out[:, h:] = k2 * c - k1 * s
    return out


def compute_spectral_geometry(nodes: List[FMMNode], Q: np.ndarray) -> Dict[str, float]:
    Sigma_Q = (Q.T @ Q) / max(Q.shape[0], 1)
    ew_q, ev_q = np.linalg.eigh(Sigma_Q)
    Sq_half = (ev_q * np.sqrt(np.maximum(ew_q, 0.0))[None, :]) @ ev_q.T

    leaves = [nd for nd in nodes if nd.is_leaf and nd.m > 1]
    rms_sigmas, ell_lbs, r_eff_qs, r_eff_isos = [], [], [], []
    for nd in leaves:
        M = Sq_half @ nd.Sigma @ Sq_half
        mu = np.maximum(np.linalg.eigvalsh(M), 0.0)
        tr_m = float(mu.sum())
        tr_sqrt_m = float(np.sqrt(mu).sum())
        if tr_m > 1e-24:
            rms_sigmas.append(math.sqrt(tr_m))
            ell_lbs.append(tr_sqrt_m)
            r_eff_qs.append((tr_sqrt_m * tr_sqrt_m) / tr_m)
        lam = np.maximum(nd.eigvals, 0.0)
        if lam.sum() > 1e-24:
            r_eff_isos.append(float(np.sqrt(lam).sum() ** 2 / lam.sum()))

    return {
        "rms_sigma": float(np.median(rms_sigmas)),
        "ell_lb_nats": float(np.median(ell_lbs)),
        "r_eff_q": float(np.median(r_eff_qs)),
        "r_eff_iso": float(np.median(r_eff_isos)),
    }


def compute_rem_stats(K: np.ndarray, Q: np.ndarray) -> Dict[str, float]:
    n = K.shape[0]
    S = Q @ K.T
    S_bulk = S[:, 1:]
    sig2 = np.var(S_bulk, axis=1)
    b2 = sig2 / (2.0 * math.log(max(n - 1, 2)))
    W = np.exp(S - S.max(axis=1, keepdims=True))
    P = W / W.sum(axis=1, keepdims=True)
    pr = 1.0 / np.sum(P * P, axis=1)
    far_end = max(4, n - 512)
    far_mass = P[:, 4:far_end].sum(axis=1)
    return {
        "b2_med": float(np.median(b2)),
        "b2_mean": float(np.mean(b2)),
        "pr_med": float(np.median(pr)),
        "pr_mean": float(np.mean(pr)),
        "far_mass_mean": float(np.mean(far_mass)),
    }


def run_model_experiments(trace_path: str, model_label: str, layers: List[int], kv_heads: List[int]) -> Dict:
    t_start = time.time()
    print("\n" + "=" * 80)
    print(f"REAL-LLM EXPERIMENT: {model_label}")
    print("=" * 80, flush=True)

    tr = np.load(trace_path)
    K_all = tr["K"]
    V_all = tr["V"]
    Q_all = tr["Q"]
    q_pos = tr["q_pos"]
    scaling = float(tr["scaling"])
    theta = float(tr["theta"])

    L, Hkv, N_seq, d = K_all.shape
    Hq = Q_all.shape[1]
    g = Hq // Hkv
    print(f"Shape: L={L}, Hkv={Hkv}, Hq={Hq}, g={g}, d={d}, N_seq={N_seq}, scaling={scaling:.5f}, theta={theta:.0f}", flush=True)

    results: Dict = {"model": model_label, "g": g, "d": d, "layers": layers, "kv_heads": kv_heads}

    # -------------------------------------------------------------------------
    # EXP 1: Score-bound slack & spectral geometry at n = 8192 (leaf size b=64)
    # -------------------------------------------------------------------------
    print("\n--- EXP 1: Score-Bound Slack & Universal Ellipsoid Lower Bound (n=8192, b=64) ---", flush=True)
    rung_idx_8k = RUNGS.index(8192)
    q_slice_8k = slice(rung_idx_8k * NQ_PER_RUNG, (rung_idx_8k + 1) * NQ_PER_RUNG)

    tree_modes = ["time", "pca_bisect", "kmeans_euc", "kmeans_sph", "q_weighted_pca"]
    bound_names = ["coord_box", "rope_best", "euclid_ball", "mahal_ell", "sqrt_ell", "mtee_diag", "pca_box", "pca_hybrid", "samuelson", "best_cert"]

    exp1_slacks = {tm: {bn: [] for bn in bound_names} for tm in tree_modes}
    exp1_cgf_width = {tm: [] for tm in tree_modes}
    exp1_cgf_err_upper = {tm: [] for tm in tree_modes}
    exp1_leaf_sigma = {tm: [] for tm in tree_modes}
    exp1_bmax_std = {tm: [] for tm in tree_modes}
    exp1_geom = {tm: [] for tm in tree_modes}
    exp1_rem = []
    exp1_global_sigma = []
    exp1_prerope_ratio = []
    exp1_onorm = []
    exp1_bound_violations = 0

    for l in layers:
        for kv in kv_heads:
            K = K_all[l, kv, :8192].astype(np.float64)
            V = V_all[l, kv, :8192].astype(np.float64)
            Q_grp = Q_all[l, kv * g : (kv + 1) * g, q_slice_8k].astype(np.float64) * scaling
            Q_flat = Q_grp.reshape(-1, d)

            exp1_rem.append(compute_rem_stats(K, Q_flat))
            S_global = Q_flat @ K[1:].T
            exp1_global_sigma.append(float(np.median(np.std(S_global, axis=1))))

            S_all = Q_flat @ K.T
            W_all = np.exp(S_all - S_all.max(axis=1, keepdims=True))
            O_all = (W_all / W_all.sum(axis=1, keepdims=True)) @ V
            exp1_onorm.append(np.linalg.norm(O_all, axis=1))

            # Pre-RoPE vs Post-RoPE variance shrinkage under PCA bisection
            K_pre = unrotate_rope(K, theta)
            nodes_pre = build_tree(K_pre, V, mode="pca_bisect", b_leaf=B_GPU)
            pre_tr = float(np.trace(np.cov(K_pre.T)))
            pre_var_ratio = float(np.mean([np.trace(nd.Sigma) for nd in nodes_pre if nd.is_leaf])) / max(pre_tr, 1e-12)
            post_tr = float(np.trace(np.cov(K.T)))

            Sigma_Q = (Q_flat.T @ Q_flat) / Q_flat.shape[0]
            ew_q, ev_q = np.linalg.eigh(Sigma_Q)
            Sq_half = (ev_q * np.sqrt(np.maximum(ew_q, 0.0))[None, :]) @ ev_q.T
            K_qw = K @ Sq_half

            Q_sub = Q_grp[:, ::4, :].reshape(-1, d)

            for tm in tree_modes:
                Kcl = K_qw if tm == "q_weighted_pca" else None
                nodes = build_tree(K, V, mode=tm, b_leaf=B_GPU, K_cluster=Kcl, compute_mtee=True)
                if tm == "pca_bisect":
                    post_var_ratio = float(np.mean([np.trace(nd.Sigma) for nd in nodes if nd.is_leaf])) / max(post_tr, 1e-12)
                    exp1_prerope_ratio.append((post_var_ratio, pre_var_ratio))
                exp1_geom[tm].append(compute_spectral_geometry(nodes, Q_flat))

                leaves = [nd for nd in nodes if nd.is_leaf and nd.m > 1]
                bmax_mat = np.zeros((Q_sub.shape[0], len(leaves)), dtype=np.float64)

                for li, nd in enumerate(leaves):
                    bds = eval_node_score_bounds(nd, Q_sub)
                    st = (K[nd.indices] - nd.k_mean) @ Q_sub.T
                    true_max = st.max(axis=0)
                    true_min = st.min(axis=0)
                    bmax_mat[:, li] = true_max + Q_sub @ nd.k_mean

                    true_kappa = true_max + np.log(np.mean(np.exp(st - true_max[None, :]), axis=0))
                    sig2 = bds["sigma2"][0]
                    exp1_leaf_sigma[tm].append(np.sqrt(np.maximum(sig2, 0.0)))

                    for bn in bound_names:
                        l_b, u_b = bds[bn]
                        slack = u_b - true_max
                        if float(slack.min()) < -1e-6 or float((true_min - l_b).min()) < -1e-6:
                            exp1_bound_violations += 1
                        exp1_slacks[tm][bn].append(slack)

                    lb, ub = bds["best_cert"]
                    km, kp = bennett_cgf_bounds_vec(sig2, lb, ub, nd.m)
                    if float((kp - true_kappa).min()) < -1e-6 or float((true_kappa - km).min()) < -1e-6:
                        exp1_bound_violations += 1
                    exp1_cgf_width[tm].append(kp - km)
                    exp1_cgf_err_upper[tm].append(kp - true_kappa)

                exp1_bmax_std[tm].append(np.std(bmax_mat, axis=1))

    onorm_all = np.concatenate(exp1_onorm)
    rem_b2 = float(np.median([r["b2_med"] for r in exp1_rem]))
    rem_pr = float(np.median([r["pr_med"] for r in exp1_rem]))
    rem_fm = float(np.mean([r["far_mass_mean"] for r in exp1_rem]))
    g_sig = float(np.median(exp1_global_sigma))
    post_vr = float(np.median([x[0] for x in exp1_prerope_ratio]))
    pre_vr = float(np.median([x[1] for x in exp1_prerope_ratio]))

    print(f"Bound certification violations (must be 0): {exp1_bound_violations}", flush=True)
    print(f"REM stats (8K): median b^2={rem_b2:.3f}, median PR={rem_pr:.1f}, mean far mass={rem_fm:.3f}, global score std={g_sig:.2f} nats")
    print(f"Output norm ||O||_2: median={np.median(onorm_all):.2f} (p10..p90: {np.quantile(onorm_all,0.1):.2f}..{np.quantile(onorm_all,0.9):.2f})")
    print(f"PCA-bisect leaf trace(Sigma)/trace(Sigma_global): post-RoPE={post_vr:.3f}, pre-RoPE={pre_vr:.3f} (ratio={post_vr/max(pre_vr,1e-9):.2f}x)")

    exp1_summary = {}
    for tm in tree_modes:
        sig_med = float(np.median(np.concatenate(exp1_leaf_sigma[tm])))
        bstd = float(np.median(np.concatenate(exp1_bmax_std[tm])))
        cgf_w = float(np.median(np.concatenate(exp1_cgf_width[tm])))
        cgf_u = float(np.median(np.concatenate(exp1_cgf_err_upper[tm])))
        geom_rms = float(np.median([x["rms_sigma"] for x in exp1_geom[tm]]))
        geom_lb = float(np.median([x["ell_lb_nats"] for x in exp1_geom[tm]]))
        geom_req = float(np.median([x["r_eff_q"] for x in exp1_geom[tm]]))
        geom_rei = float(np.median([x["r_eff_iso"] for x in exp1_geom[tm]]))
        sl_med = {bn: float(np.median(np.concatenate(exp1_slacks[tm][bn]))) for bn in bound_names}
        sl_p10 = {bn: float(np.quantile(np.concatenate(exp1_slacks[tm][bn]), 0.1)) for bn in bound_names}
        sl_p90 = {bn: float(np.quantile(np.concatenate(exp1_slacks[tm][bn]), 0.9)) for bn in bound_names}
        exp1_summary[tm] = {
            "leaf_sigma_med": sig_med, "bmax_std": bstd, "cgf_width_med": cgf_w, "cgf_upper_slack_med": cgf_u,
            "geom_rms_sigma": geom_rms, "geom_ell_lb_nats": geom_lb, "r_eff_q": geom_req, "r_eff_iso": geom_rei,
            "slack_med": sl_med, "slack_p10": sl_p10, "slack_p90": sl_p90,
        }
        print(
            f"  [{tm:14s}] sigma_C={sig_med:4.2f} (glob {g_sig:4.2f}) | bmax_std={bstd:4.2f} | "
            f"r_eff(Q)={geom_req:4.1f}, r_eff(I)={geom_rei:4.1f}, UnivEllLB={geom_lb:5.2f} nats\n"
            f"     Slacks (med): cbox={sl_med['coord_box']:5.2f}, rope={sl_med['rope_best']:5.2f}, "
            f"ball={sl_med['euclid_ball']:5.2f}, mahal={sl_med['mahal_ell']:5.2f}, "
            f"sqrt={sl_med['sqrt_ell']:5.2f}, mtee={sl_med['mtee_diag']:5.2f}, "
            f"pbox={sl_med['pca_box']:5.2f}, phyb={sl_med['pca_hybrid']:5.2f}, "
            f"sam={sl_med['samuelson']:5.2f} => BEST={sl_med['best_cert']:5.2f} ({sl_p10['best_cert']:.1f}..{sl_p90['best_cert']:.1f})\n"
            f"     Bennett CGF: width(k+-k-)={cgf_w:5.2f} nats, upper_slack(k+-k)={cgf_u:5.2f} nats",
            flush=True,
        )
    results["exp1"] = exp1_summary
    results["exp1_meta"] = {
        "violations": exp1_bound_violations, "b2_med": rem_b2, "pr_med": rem_pr, "far_mass_mean": rem_fm,
        "global_sigma": g_sig, "onorm_med": float(np.median(onorm_all)),
        "post_var_ratio": post_vr, "pre_var_ratio": pre_vr,
    }

    # -------------------------------------------------------------------------
    # EXP 1B: Leaf Size Sweep b in {16, 32, 64, 128} at n=8192
    # -------------------------------------------------------------------------
    print("\n--- EXP 1B: Leaf Size Sweep b in {16, 32, 64, 128} at n=8192 ---", flush=True)
    exp1b = {}
    for tm in ("time", "pca_bisect", "kmeans_euc"):
        exp1b[tm] = {}
        for b_sz in (16, 32, 64, 128):
            sl_best, sl_cbox, sig_list, lb_list = [], [], [], []
            for l in layers[::2]:
                for kv in kv_heads[:2]:
                    K = K_all[l, kv, :8192].astype(np.float64)
                    V = V_all[l, kv, :8192].astype(np.float64)
                    Q_sub = (Q_all[l, kv * g : (kv + 1) * g, q_slice_8k][:, ::8, :].astype(np.float64) * scaling).reshape(-1, d)
                    nodes = build_tree(K, V, mode=tm, b_leaf=b_sz)
                    lb_list.append(compute_spectral_geometry(nodes, Q_sub)["ell_lb_nats"])
                    for nd in nodes:
                        if not nd.is_leaf or nd.m <= 1:
                            continue
                        bds = eval_node_score_bounds(nd, Q_sub)
                        tmax = ((K[nd.indices] - nd.k_mean) @ Q_sub.T).max(axis=0)
                        sl_best.append(bds["best_cert"][1] - tmax)
                        sl_cbox.append(bds["coord_box"][1] - tmax)
                        sig_list.append(np.sqrt(np.maximum(bds["sigma2"][0], 0.0)))
            exp1b[tm][b_sz] = {
                "sigma_med": float(np.median(np.concatenate(sig_list))),
                "cbox_slack": float(np.median(np.concatenate(sl_cbox))),
                "best_slack": float(np.median(np.concatenate(sl_best))),
                "ell_lb": float(np.median(lb_list)),
            }
            x = exp1b[tm][b_sz]
            print(f"  {tm:10s} b={b_sz:3d}: sigma_C={x['sigma_med']:4.2f}, cbox_slack={x['cbox_slack']:5.2f}, best_slack={x['best_slack']:5.2f}, UnivEllLB={x['ell_lb']:5.2f}", flush=True)
    results["exp1b"] = exp1b

    # -------------------------------------------------------------------------
    # EXP 2: Certified Log-Semiring FMM & Oracles across n = 1K, 2K, 4K, 8K
    # Runs abs and rel simultaneously in ONE traversal!
    # -------------------------------------------------------------------------
    print("\n--- EXP 2: Certified FMM & Oracles Scaling across n = 1K, 2K, 4K, 8K (b=64) ---", flush=True)
    eps_desc = [0.10, 0.05, 0.01]
    eps_asc = [0.01, 0.05, 0.10]
    exp2_modes = ["time", "pca_bisect", "kmeans_euc", "kmeans_sph", "q_weighted_pca"]
    q_offsets = [0, 8]  # 2 queries/rung -> Qwen2.5: 196 head-queries/rung, Qwen3: 112 head-queries/rung!

    exp2_data = {"abs": {tm: {} for tm in exp2_modes}, "rel": {tm: {} for tm in exp2_modes}}
    fmm_violations = 0
    per_head_8k_diag = []

    for tm in exp2_modes:
        t_tm = time.time()
        for n in RUNGS:
            ridx = RUNGS.index(n)

            acc = {
                rtag: {
                    e: {
                        "cert_cl_sh": [], "cert_cl_gqa": [], "cert_cl_gqa4": [], "cert_cl_int": [], "cert_cl_err": [],
                        "cert_pr_sh": [], "cert_pr_gqa": [],
                        "tight_cl_sh": [], "tight_cl_gqa": [], "tight_cl_gqa4": [],
                        "or_mass_sh": [], "or_mass_gqa": [], "or_mass_gqa4": [],
                        "or_drop_sh": [], "or_drop_gqa": [], "or_drop_gqa4": [],
                        "or_mean_sh": [], "or_mean_gqa": [], "or_mean_gqa4": [],
                        "or_aff_sh": [], "or_aff_gqa": [], "or_aff_gqa4": [],
                    }
                    for e in eps_asc
                }
                for rtag in ("abs", "rel")
            }

            for l in layers:
                for kv in kv_heads:
                    K_tree = K_all[l, kv, :n].astype(np.float64)
                    V_tree = V_all[l, kv, :n].astype(np.float64)

                    Kcl = None
                    if tm == "q_weighted_pca":
                        Q_r = (Q_all[l, kv * g : (kv + 1) * g, ridx * NQ_PER_RUNG : (ridx + 1) * NQ_PER_RUNG].astype(np.float64) * scaling).reshape(-1, d)
                        Sq = (Q_r.T @ Q_r) / Q_r.shape[0]
                        ew, ev = np.linalg.eigh(Sq)
                        Kcl = K_tree @ ((ev * np.sqrt(np.maximum(ew, 0.0))[None, :]) @ ev.T)

                    nodes = build_tree(K_tree, V_tree, mode=tm, b_leaf=B_GPU, K_cluster=Kcl, compute_mtee=False, cache_leaf_res=True)
                    leaf_size_map = {nd.node_id: nd.m for nd in nodes if nd.is_leaf}

                    for off in q_offsets:
                        q_idx = ridx * NQ_PER_RUNG + off
                        pos_real = int(q_pos[q_idx])
                        if pos_real >= n:
                            K_fr = K_all[l, kv, n : pos_real + 1].astype(np.float64)
                            V_fr = V_all[l, kv, n : pos_real + 1].astype(np.float64)
                        else:
                            K_fr, V_fr = None, None

                        Q_grp = Q_all[l, kv * g : (kv + 1) * g, q_idx].astype(np.float64) * scaling

                        K_full = np.concatenate([K_tree, K_fr], axis=0) if K_fr is not None else K_tree
                        V_full = np.concatenate([V_tree, V_fr], axis=0) if V_fr is not None else V_tree
                        S_ex = Q_grp @ K_full.T
                        W_ex = np.exp(S_ex - S_ex.max(axis=1, keepdims=True))
                        P_ex = W_ex / W_ex.sum(axis=1, keepdims=True)
                        O_true_grp = P_ex @ V_full
                        O_norm_grp = np.linalg.norm(O_true_grp, axis=1)

                        or_res = eval_tree_oracles_both(nodes, K_tree, V_tree, Q_grp, eps_asc, K_fringe=K_fr, V_fringe=V_fr)
                        for rtag in ("abs", "rel"):
                            for e in eps_asc:
                                for key, name in (("mass", "or_mass"), ("drop", "or_drop"), ("mean_cl", "or_mean"), ("aff_cl", "or_aff")):
                                    sh, u_g, u_4 = or_res[rtag][e][key]
                                    acc[rtag][e][f"{name}_sh"].append(sh)
                                    acc[rtag][e][f"{name}_gqa"].append(u_g)
                                    acc[rtag][e][f"{name}_gqa4"].append(u_4)

                        cl_leaves = {rtag: {e: [] for e in eps_asc} for rtag in ("abs", "rel")}
                        pr_leaves = {rtag: {e: [] for e in eps_asc} for rtag in ("abs", "rel")}
                        tg_leaves = {rtag: {e: [] for e in eps_asc} for rtag in ("abs", "rel")}

                        for h in range(g):
                            q = Q_grp[h]
                            O_true = O_true_grp[h]

                            snaps_cl = run_certified_fmm_both_modes(nodes, K_tree, V_tree, q, eps_desc, mode="closure", oracle_tight_score=False, K_fringe=K_fr, V_fringe=V_fr)
                            snaps_pr = run_certified_fmm_both_modes(nodes, K_tree, V_tree, q, eps_desc, mode="prune", oracle_tight_score=False, K_fringe=K_fr, V_fringe=V_fr)
                            snaps_tg = run_certified_fmm_both_modes(nodes, K_tree, V_tree, q, eps_desc, mode="closure", oracle_tight_score=True, K_fringe=K_fr, V_fringe=V_fr)

                            for rtag in ("abs", "rel"):
                                for e in eps_asc:
                                    target_chk = (e * O_norm_grp[h]) if rtag == "rel" else e

                                    rc = snaps_cl[rtag][e]
                                    err_c = float(np.linalg.norm(rc["O_hat"] - O_true))
                                    if err_c > rc["cert_eta"] + 1e-8 or err_c > target_chk + 1e-8:
                                        fmm_violations += 1
                                    acc[rtag][e]["cert_cl_sh"].append(rc["opened_frac"])
                                    acc[rtag][e]["cert_cl_int"].append(rc["internal_evals"])
                                    acc[rtag][e]["cert_cl_err"].append(err_c / max(O_norm_grp[h], 1e-12) if rtag == "rel" else err_c)
                                    cl_leaves[rtag][e].append(set(rc["opened_leaf_ids"]))

                                    rp = snaps_pr[rtag][e]
                                    err_p = float(np.linalg.norm(rp["O_hat"] - O_true))
                                    if err_p > rp["cert_eta"] + 1e-8 or err_p > target_chk + 1e-8:
                                        fmm_violations += 1
                                    acc[rtag][e]["cert_pr_sh"].append(rp["opened_frac"])
                                    pr_leaves[rtag][e].append(set(rp["opened_leaf_ids"]))

                                    rt = snaps_tg[rtag][e]
                                    err_t = float(np.linalg.norm(rt["O_hat"] - O_true))
                                    if err_t > rt["cert_eta"] + 1e-8 or err_t > target_chk + 1e-8:
                                        fmm_violations += 1
                                    acc[rtag][e]["tight_cl_sh"].append(rt["opened_frac"])
                                    tg_leaves[rtag][e].append(set(rt["opened_leaf_ids"]))

                            if tm == "pca_bisect" and n == 8192 and off == 0:
                                s_bulk = S_ex[h, 1:n]
                                b2_h = float(np.var(s_bulk) / (2.0 * math.log(n - 1)))
                                pr_h = float(1.0 / np.sum(P_ex[h] ** 2))
                                per_head_8k_diag.append({
                                    "layer": l, "kv": kv, "h": h,
                                    "b2": b2_h, "pr": pr_h, "onorm": float(O_norm_grp[h]),
                                    "cert_cl_rel005": snaps_cl["rel"][0.05]["opened_frac"],
                                    "tight_cl_rel005": snaps_tg["rel"][0.05]["opened_frac"],
                                    "cert_cl_abs005": snaps_cl["abs"][0.05]["opened_frac"],
                                    "cert_cl_rel010": snaps_cl["rel"][0.10]["opened_frac"],
                                })

                        for rtag in ("abs", "rel"):
                            for e in eps_asc:
                                def ufrac(sets_l):
                                    u = set().union(*sets_l)
                                    return sum(leaf_size_map[nid] for nid in u) / n

                                acc[rtag][e]["cert_cl_gqa"].append(ufrac(cl_leaves[rtag][e]))
                                acc[rtag][e]["cert_cl_gqa4"].append(ufrac(cl_leaves[rtag][e][:4]))
                                acc[rtag][e]["cert_pr_gqa"].append(ufrac(pr_leaves[rtag][e]))
                                acc[rtag][e]["tight_cl_gqa"].append(ufrac(tg_leaves[rtag][e]))
                                acc[rtag][e]["tight_cl_gqa4"].append(ufrac(tg_leaves[rtag][e][:4]))

            for rtag in ("abs", "rel"):
                exp2_data[rtag][tm][str(n)] = {
                    str(e): {k: float(np.mean(v)) for k, v in acc[rtag][e].items()}
                    for e in eps_asc
                }

        ns = np.array(RUNGS, dtype=np.float64)
        for rtag in ("abs", "rel"):
            alphas = {}
            for e in eps_asc:
                es = str(e)
                alphas[es] = {}
                for metric in ("cert_cl_sh", "cert_cl_gqa", "cert_cl_gqa4", "cert_pr_sh", "cert_pr_gqa", "tight_cl_sh", "tight_cl_gqa", "or_mass_sh", "or_mass_gqa", "or_drop_sh", "or_drop_gqa", "or_mean_sh", "or_mean_gqa", "or_aff_sh", "or_aff_gqa"):
                    work = np.array([exp2_data[rtag][tm][str(n)][es][metric] * n for n in RUNGS])
                    alphas[es][metric] = float(np.polyfit(np.log(ns), np.log(np.maximum(work, 1.0)), 1)[0])
                wtot = np.array([exp2_data[rtag][tm][str(n)][es]["cert_cl_sh"] * n + exp2_data[rtag][tm][str(n)][es]["cert_cl_int"] for n in RUNGS])
                alphas[es]["cert_cl_totwork"] = float(np.polyfit(np.log(ns), np.log(np.maximum(wtot, 1.0)), 1)[0])
            exp2_data[rtag][tm]["alpha"] = alphas

        print(f"\n  [Tree={tm:14s}] finished in {time.time() - t_tm:.1f}s:", flush=True)
        for rtag in ("rel", "abs"):
            print(f"    -- Tolerance: {rtag.upper()} --")
            for e in eps_asc:
                es = str(e)
                s8 = exp2_data[rtag][tm]["8192"][es]
                al = exp2_data[rtag][tm]["alpha"][es]
                f_seq = "/".join(f"{exp2_data[rtag][tm][str(n)][es]['cert_cl_sh']*100:4.1f}%" for n in RUNGS)
                tg_seq = "/".join(f"{exp2_data[rtag][tm][str(n)][es]['tight_cl_sh']*100:4.1f}%" for n in RUNGS)
                print(
                    f"      eps={e:4.2f} | CertCl(SH)[1K..8K]={f_seq} (a={al['cert_cl_sh']:.2f}, GQA@8K={s8['cert_cl_gqa']:5.1%}, a_gqa={al['cert_cl_gqa']:.2f}, err={s8['cert_cl_err']:.4f})\n"
                    f"               | CertPr@8K={s8['cert_pr_sh']:5.1%}/{s8['cert_pr_gqa']:5.1%} | "
                    f"TightScore(SH)[1K..8K]={tg_seq} (a={al['tight_cl_sh']:.2f}, GQA@8K={s8['tight_cl_gqa']:5.1%}, a_gqa={al['tight_cl_gqa']:.2f})\n"
                    f"               | Oracles@8K(SH/GQA): Mass={s8['or_mass_sh']:4.1%}/{s8['or_mass_gqa']:4.1%} (a={al['or_mass_sh']:.2f}/{al['or_mass_gqa']:.2f}) | "
                    f"Drop={s8['or_drop_sh']:4.1%}/{s8['or_drop_gqa']:4.1%} (a={al['or_drop_sh']:.2f}/{al['or_drop_gqa']:.2f}) | "
                    f"MeanCl={s8['or_mean_sh']:4.1%}/{s8['or_mean_gqa']:4.1%} | AffCl={s8['or_aff_sh']:4.1%}/{s8['or_aff_gqa']:4.1%}",
                    flush=True,
                )

    print(f"\nTOTAL Certified FMM Violations across ALL runs (must be 0): {fmm_violations}", flush=True)
    if per_head_8k_diag:
        certs = np.array([x["cert_cl_rel005"] for x in per_head_8k_diag])
        tights = np.array([x["tight_cl_rel005"] for x in per_head_8k_diag])
        b2s = np.array([x["b2"] for x in per_head_8k_diag])
        prs = np.array([x["pr"] for x in per_head_8k_diag])
        print(
            f"Per-head 8K (pca_bisect, rel eps=0.05, N={len(certs)} heads): "
            f"CertCl min={certs.min():.1%}, p10={np.quantile(certs,0.1):.1%}, med={np.median(certs):.1%}, p90={np.quantile(certs,0.9):.1%}, max={certs.max():.1%} | "
            f"TightScore min={tights.min():.1%}, med={np.median(tights):.1%}, max={tights.max():.1%}"
        )
        if np.std(certs) > 1e-6:
            print(f"  Corr(CertCl_opened, b^2)={np.corrcoef(certs, b2s)[0,1]:+.3f}, Corr(CertCl_opened, log(PR))={np.corrcoef(certs, np.log(prs))[0,1]:+.3f}")
        if np.std(tights) > 1e-6:
            print(f"  Corr(TightScore_opened, b^2)={np.corrcoef(tights, b2s)[0,1]:+.3f}, Corr(TightScore_opened, log(PR))={np.corrcoef(tights, np.log(prs))[0,1]:+.3f}")

    results["exp2"] = exp2_data
    results["fmm_violations"] = fmm_violations
    results["per_head_8k_diag"] = per_head_8k_diag
    results["elapsed_sec"] = time.time() - t_start
    print(f"[done] {model_label} finished in {results['elapsed_sec']:.1f}s", flush=True)
    return results


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--extract-only", action="store_true")
    ap.add_argument("--skip-synthetic", action="store_true")
    ap.add_argument("--models", default="qwen25,qwen3")
    args = ap.parse_args()

    wanted = [x.strip() for x in args.models.split(",") if x.strip()]
    traces = {}
    if "qwen25" in wanted:
        traces["qwen25"] = extract_model_trace("Qwen/Qwen2.5-0.5B", "qwen25_05b")
    if "qwen3" in wanted:
        traces["qwen3"] = extract_model_trace("Qwen/Qwen3-0.6B", "qwen3_06b")

    if args.extract_only:
        return

    all_res = {}
    if not args.skip_synthetic:
        all_res["synthetic_control"] = run_synthetic_control()

    if "qwen25" in wanted:
        all_res["qwen25"] = run_model_experiments(
            traces["qwen25"],
            "Qwen/Qwen2.5-0.5B (PG-19 8K, d=64, g=7)",
            layers=[0, 6, 12, 18, 23],
            kv_heads=[0, 1],
        )

    if "qwen3" in wanted:
        all_res["qwen3"] = run_model_experiments(
            traces["qwen3"],
            "Qwen/Qwen3-0.6B (PG-19 8K, QK-norm, d=128, g=2)",
            layers=[0, 7, 14, 21, 27],
            kv_heads=[0, 2, 4, 6],
        )

    out_json = os.path.join(OUT_DIR, "dir1_results.json")
    with open(out_json, "w") as f:
        json.dump(all_res, f, indent=2)
    print(f"\nSaved full structured results to {out_json}", flush=True)


if __name__ == "__main__":
    main()
