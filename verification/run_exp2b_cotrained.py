#!/usr/bin/env python3
"""Reproducer for Experiment 2B (Co-Trained Low-d_int Transformer CPU Proof) in
results/e2e_cpu_suite.json -> exp2b_cotrained_low_dint.

Compares three matched 2-layer byte-level Transformers trained for 250 AdamW steps
on real PG-19 text (seed=42, batch 16 x 256):
  - standard_dk32: unconstrained 32-dim keys with standard RoPE
  - codesigned_dint4: 2-dim unrotated content keys + 1 decoupled rotary plane (1 rad/tok) -> d_k=4
  - codesigned_dint6: 4-dim unrotated content keys + 1 decoupled rotary plane (1 rad/tok) -> d_k=6
Evaluates validation bits/byte at 4K and exact certified Log-Semiring FMM total work
(opened leaf tokens + internal node evaluations, b_leaf=32, 0 violations) across n in {512,1K,2K,4K}
and relative tolerances eps in {0.05, 0.01, 0.002} on all 4 layer-2 heads (last 16 queries/prefix).
"""
from __future__ import annotations

import json
import math
import sys
from pathlib import Path

import numpy as np
import torch
import torch.nn.functional as F

sys.path.insert(0, str(Path(__file__).resolve().parent))
import fmm_cert as D1
import run_e2e_cpu_suite as S


def run_exp2b(update_json: bool = False) -> dict:
    raw_txt = S.load_domain_text("pg19", min_chars=120000)
    data = np.frombuffer(raw_txt.encode("utf-8", errors="ignore"), dtype=np.uint8).astype(np.int64)
    train_data = torch.from_numpy(data[:90000])
    val_data = torch.from_numpy(data[90000:100000])

    out = {}
    for label, d_kb in [("standard_dk32", None), ("codesigned_dint4", 2), ("codesigned_dint6", 4)]:
        torch.manual_seed(42)
        m = S.TinyTransformer(vocab=256, D=128, H=4, d_head=32, d_key_bottleneck=d_kb, n_layers=2)
        opt = torch.optim.AdamW(m.parameters(), lr=3e-3, weight_decay=0.01)
        m.train()
        for _ in range(250):
            ix = torch.randint(0, len(train_data) - 257, (16,))
            xb = torch.stack([train_data[i : i + 256] for i in ix])
            yb = torch.stack([train_data[i + 1 : i + 257] for i in ix])
            logits, _ = m(xb)
            loss = F.cross_entropy(logits.view(-1, 256), yb.view(-1))
            opt.zero_grad()
            loss.backward()
            opt.step()
        m.eval()
        with torch.no_grad():
            vx = val_data[:4096].unsqueeze(0)
            v_logits, (Q_cap, K_cap, V_cap) = m(vx, capture_layer=1)
            val_bpb = float(F.cross_entropy(v_logits[0, :-1], val_data[1:4096]).item() / math.log(2.0))
        Ns = [512, 1024, 2048, 4096]
        dk_eff = K_cap.shape[-1]
        sc = 1.0 / math.sqrt(dk_eff)
        Kc0 = K_cap[0, 0].numpy()
        sv0 = np.linalg.svd(Kc0 - Kc0.mean(0, keepdims=True), compute_uv=False)
        s2 = sv0 * sv0
        r_eff = float((s2.sum() ** 2) / (s2 * s2).sum())
        by_eps = {}
        tot_viol = 0
        for ep in (0.05, 0.01, 0.002):
            op_by_n, tot_by_n, int_by_n = [], [], []
            for n in Ns:
                ops, tots, ints = [], [], []
                for h_i in range(4):
                    Kn = K_cap[0, h_i, :n].numpy().astype(np.float64)
                    Vn = V_cap[0, h_i, :n].numpy().astype(np.float64)
                    Qn = Q_cap[0, h_i, n - 16 : n].numpy().astype(np.float64)
                    tree = D1.build_tree(Kn, Vn, mode="pca_bisect", b_leaf=32)
                    for qi in range(Qn.shape[0]):
                        qv = Qn[qi] * sc
                        s_all = Kn @ qv
                        w_all = np.exp(s_all - s_all.max())
                        O_true = (w_all / w_all.sum()) @ Vn
                        snaps = D1.run_certified_fmm_both_modes(tree, Kn, Vn, qv, [ep], mode="closure")
                        res = snaps["rel"][ep]
                        if float(np.linalg.norm(res["O_hat"] - O_true)) > ep * float(np.linalg.norm(O_true)) * (1.0 + 1e-4):
                            tot_viol += 1
                        tok_op = float(res["opened_frac"]) * n
                        ie = float(res["internal_evals"])
                        ops.append(float(res["opened_frac"]))
                        ints.append(ie)
                        tots.append(tok_op + ie)
                op_by_n.append(float(np.mean(ops)))
                int_by_n.append(float(np.mean(ints)))
                tot_by_n.append(float(np.mean(tots)))
            alpha_tot = float(np.polyfit(np.log(Ns), np.log(np.maximum(tot_by_n, 1.0)), 1)[0])
            by_eps[str(ep)] = {
                "opened_frac": [round(x, 4) for x in op_by_n],
                "int_evals": [round(x, 1) for x in int_by_n],
                "total_work": [round(x, 1) for x in tot_by_n],
                "alpha_total_work": round(alpha_tot, 4),
            }
        out[label] = {
            "d_key": int(dk_eff),
            "r_eff_post_rope": round(r_eff, 2),
            "val_bpb_4k": round(val_bpb, 4),
            "Ns": Ns,
            "by_eps": by_eps,
            "violations": tot_viol,
        }
    if update_json:
        p = Path(__file__).resolve().parents[1] / "results" / "e2e_cpu_suite.json"
        d = json.loads(p.read_text())
        d["exp2b_cotrained_low_dint"] = out
        p.write_text(json.dumps(d, indent=2))
    return out


if __name__ == "__main__":
    res = run_exp2b(update_json=("--write" in sys.argv))
    print(json.dumps(res, indent=2))
