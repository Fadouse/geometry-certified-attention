#!/usr/bin/env python3
"""Parse the 7 completed Exp 1 runs from results/e2e_cpu_suite.log,
run the 8th (Qwen3-0.6B 8K PG-19 using low-RAM past.crop instead of deepcopy),
run Exp 2A (exact Schatten-1 phase diagram alpha(d_int)), and
run Exp 2B (co-trained low-d_int Transformer CPU proof), saving the unified JSON!
"""
from __future__ import annotations

import gc
import json
import math
import os
import re
import sys
import time
from pathlib import Path
from typing import Dict, List

import numpy as np
import torch
import torch.nn.functional as F
from transformers import AttentionInterface, AutoModelForCausalLM, AutoTokenizer
from transformers.integrations.sdpa_attention import sdpa_attention_forward

torch.set_num_threads(4)
sys.path.insert(0, str(Path(__file__).resolve().parent))
import run_e2e_cpu_suite as S

ROOT = Path(__file__).resolve().parents[1]
OUT_DIR = ROOT / "results"
LOG_PATH = OUT_DIR / "e2e_cpu_suite.log"


def parse_completed_exp1(log_path: Path) -> List[Dict]:
    txt = log_path.read_text(encoding="utf-8", errors="ignore")
    blocks = re.split(r"=+\s*EXP 1:\s*", txt)[1:]
    parsed = []
    for blk in blocks:
        m_hdr = re.match(r"([^\s|]+)\s*\|\s*([^\s|]+)\s*\|\s*N=(\d+)\s*\(decode=(\d+)\)", blk)
        if not m_hdr:
            continue
        model, domain, n_tot, n_dec = m_hdr.group(1), m_hdr.group(2), int(m_hdr.group(3)), int(m_hdr.group(4))
        m_ref = re.search(r"\[Dense Reference\]\s*PPL=([0-9.]+),\s*CE=([0-9.]+)", blk)
        if not m_ref:
            continue
        dense_ppl, dense_ce = float(m_ref.group(1)), float(m_ref.group(2))
        m_seg = re.search(r"OLS segment fit \(M=(\d+)\)", blk)
        seg_len = int(m_seg.group(1)) if m_seg else 1024
        runs = []
        for line in blk.splitlines():
            mr = re.search(
                r"\[\s*(\w+)\s+b=\s*(\d+)\s+p=\s*([0-9.]+)\]\s*"
                r"KL=([0-9.]+)\s*\(max=([0-9.]+)\)\s*dCE=([+-]?[0-9.]+)\s*Top1=\s*([0-9.]+)%\s*\|\s*"
                r"V_rows=\s*([0-9.]+)/(\d+)\s*\(skip=\s*([0-9.]+)%\)\s*KV=\s*([0-9.]+)%\s*\|\s*"
                r"viol=(\d+)/(\d+)\s*max_r=([0-9.]+)",
                line,
            )
            if not mr:
                continue
            mode = mr.group(1)
            kb = int(mr.group(2))
            param = float(mr.group(3))
            dce = float(mr.group(6))
            rec = {
                "mode": mode, "key_bits": kb,
                "eps_res": param if mode == "s2ra" else None,
                "tau_unif": param if mode != "s2ra" else None,
                "ppl": round(math.exp(dense_ce + dce), 4),
                "dce": dce,
                "kl_mean": float(mr.group(4)),
                "kl_max": float(mr.group(5)),
                "top1_agree": round(float(mr.group(7)) / 100.0, 4),
                "v_rows_read_mean": float(mr.group(8)),
                "v_skip_pct": float(mr.group(10)),
                "logical_kv_ratio": round(float(mr.group(11)) / 100.0, 4),
                "cert_violations": int(mr.group(12)),
                "cert_checks": int(mr.group(13)),
                "cert_max_ratio": float(mr.group(14)),
            }
            ma = re.search(r"auto\[sink=([0-9.]+)%,loc=([0-9.]+)%,far=([0-9.]+)%\]", line)
            if ma:
                rec["auto_sink4_open_pct"] = float(ma.group(1))
                rec["auto_local512_open_pct"] = float(ma.group(2))
                rec["auto_far_open_pct"] = float(ma.group(3))
            runs.append(rec)
        if len(runs) >= 17:
            parsed.append({
                "model": model, "domain": domain, "n_total": n_tot, "n_decode": n_dec,
                "seg_len": seg_len, "dense_ppl": dense_ppl, "dense_ce": dense_ce, "runs": runs,
            })
    return parsed


def run_qwen3_8k_lowram() -> Dict:
    """Memory-safe Qwen3-0.6B 8K PG-19 using bfloat16 weights + past_base.crop(T_pre) (no deepcopy!)."""
    model_name, domain, n_total, n_decode, seg_len = "Qwen/Qwen3-0.6B", "pg19", 8192, 64, 2048
    t0 = time.time()
    print(f"\n================ EXP 1 (LOW-RAM): {model_name} | {domain} | N={n_total} ================", flush=True)
    tok = AutoTokenizer.from_pretrained(model_name, local_files_only=bool(os.environ.get("HF_HUB_OFFLINE")))
    text = S.load_domain_text(domain, min_chars=90000)
    ids = tok(text, add_special_tokens=False)["input_ids"][:n_total]
    T_pre = n_total - n_decode
    x = torch.tensor([ids], dtype=torch.long)

    STATE: Dict = {
        "mode": "exact", "eps_res": 0.05, "tau_unif": 1e-4, "key_bits": 16,
        "h_in_norm": {}, "pre_K8": {}, "seg_info": {}, "WO": {}, "D": 0, "H": 0,
        "total_v_opened": [], "cert_checks": 0, "cert_violations": 0, "cert_max_ratio": 0.0,
        "sinks_auto_opened": [], "local512_opened": [], "far_opened": [],
    }

    def hook_attn(module, query, key, value, attention_mask, scaling=None, dropout=0.0, **kw):
        l = module.layer_idx
        sc = float(scaling if scaling is not None else key.shape[-1] ** -0.5)
        Sq, Sk = query.shape[2], key.shape[2]
        if attention_mask is None and Sq > 1 and Sq != Sk:
            pos_q = torch.arange(Sk - Sq, Sk, device=query.device)
            pos_k = torch.arange(Sk, device=query.device)
            attention_mask = (pos_k[None, :] <= pos_q[:, None])[None, None, :, :]
        mode = STATE["mode"]
        if mode == "exact" or Sq != n_decode:
            return sdpa_attention_forward(module, query, key, value, attention_mask, dropout=dropout, scaling=scaling, **kw)

        _, Hh, Sq, d_h = query.shape
        Hkv = key.shape[1]
        g = Hh // Hkv
        T = key.shape[2]
        pos = torch.arange(T_pre, T)
        kpos = torch.arange(T)
        causal = kpos[None, :] <= pos[:, None]
        hn = STATE["h_in_norm"][l]
        eps_head = STATE["eps_res"] * hn / math.sqrt(STATE["H"])
        out = torch.zeros((Hh, Sq, d_h), dtype=torch.float32)

        for m in range(Hkv):
            q = query[0, m * g : (m + 1) * g].float() * sc
            K_exact = key[0, m].float()
            V_exact = value[0, m].float()
            K_scan = K_exact.clone()
            if STATE["key_bits"] == 8:
                K_scan[:T_pre] = STATE["pre_K8"][l][m]
            scores = torch.einsum("gqd,td->gqt", q, K_scan).masked_fill(~causal[None], S.NEG_INF)
            P = torch.softmax(scores, dim=-1)
            P_pre, P_suf = P[:, :, :T_pre], P[:, :, T_pre:]
            info = STATE["seg_info"][l][m]
            Vhat_pre, V_pre = info["Vhat"], V_exact[:T_pre]

            if mode == "s2ra":
                hot_pre, n_op = S.certified_s2ra_group_step(P_pre, info["seg_bounds"], info["sigma1_proj"], eps_head)
                STATE["sinks_auto_opened"].append(float(hot_pre[:, :4].float().mean().item()))
                STATE["local512_opened"].append(float(hot_pre[:, T_pre - 512 : T_pre].float().mean().item()))
                STATE["far_opened"].append(float(hot_pre[:, 4 : T_pre - 512].float().mean().item()))
                n_v_mean = float(n_op.mean())
            else:
                far_pre = (kpos[:T_pre][None, :] >= 4) & (kpos[:T_pre][None, :] <= (pos[:, None] - 512))
                hot_pre = (~far_pre) | (far_pre & (P_pre.amax(dim=0) >= STATE["tau_unif"]))
                n_v_mean = float(hot_pre.float().sum(-1).mean().item())
            STATE["total_v_opened"].append(n_v_mean)
            hot_f = hot_pre.float()
            if mode == "uniform_drop":
                O_pre = torch.einsum("gqt,td->gqd", P_pre * hot_f[None], V_pre)
            else:
                O_pre = (
                    torch.einsum("gqt,td->gqd", P_pre * hot_f[None], V_pre)
                    + torch.einsum("gqt,td->gqd", P_pre * (1.0 - hot_f)[None], Vhat_pre)
                )
            O_suf = torch.einsum("gqt,td->gqd", P_suf, V_exact[T_pre:])
            O_grp = O_pre + O_suf
            out[m * g : (m + 1) * g] = O_grp
            if mode == "s2ra" and STATE["key_bits"] == 16:
                O_true = torch.einsum("gqt,td->gqd", P_pre, V_pre) + O_suf
                proj_err = torch.einsum("gDd,gqd->gqD", STATE["WO"][l][m], O_grp - O_true).norm(dim=-1)
                ratio = proj_err / (eps_head[None, :] + 1e-12)
                STATE["cert_checks"] += int(ratio.numel())
                STATE["cert_violations"] += int((ratio > 1.0 + 1e-4).sum().item())
                STATE["cert_max_ratio"] = max(STATE["cert_max_ratio"], float(ratio.max().item()))
        return out.transpose(0, 1).unsqueeze(0).to(query.dtype), None

    aname = f"s2ra_q3_8k_{os.getpid()}"
    AttentionInterface.register(aname, hook_attn)
    model = AutoModelForCausalLM.from_pretrained(model_name, attn_implementation=aname, dtype=torch.float32, local_files_only=bool(os.environ.get("HF_HUB_OFFLINE"))).eval()
    cfg = model.config
    L, D, H, Hkv = cfg.num_hidden_layers, cfg.hidden_size, cfg.num_attention_heads, cfg.num_key_value_heads
    g, d = H // Hkv, getattr(cfg, "head_dim", None) or (D // H)
    STATE["D"], STATE["H"] = D, H

    ln_hooks = []
    for l, ly in enumerate(model.model.layers):
        def _mk(idx):
            def _fn(mod, args):
                hs = args[0]
                if hs.shape[1] == n_decode:
                    STATE["h_in_norm"][idx] = hs[0].detach().float().norm(dim=-1)
            return _fn
        ln_hooks.append(ly.input_layernorm.register_forward_pre_hook(_mk(l)))
        wo_w = ly.self_attn.o_proj.weight.detach().float().view(D, Hkv, g, d).permute(1, 2, 0, 3).contiguous()
        STATE["WO"][l] = [wo_w[m] for m in range(Hkv)]

    with torch.no_grad():
        past_base = None
        for a in range(0, T_pre, 512):
            b = min(T_pre, a + 512)
            past_base = model(input_ids=x[:, a:b], past_key_values=past_base, use_cache=True).past_key_values
        for l in range(L):
            k_l = past_base.layers[l].keys[0].detach().float()
            v_l = past_base.layers[l].values[0].detach().float()
            STATE["seg_info"][l], STATE["pre_K8"][l] = [], []
            for m in range(Hkv):
                STATE["seg_info"][l].append(S.fit_unregularized_ols_segments(k_l[m], v_l[m], STATE["WO"][l][m], seg_len=seg_len))
                STATE["pre_K8"][l].append(S.quantize_keys_group64(k_l[m], bits=8))
        print(f"  [prefill + OLS fit M={seg_len}] done in {time.time()-t0:.1f}s", flush=True)

        STATE["mode"] = "exact"
        logits_ref = model(input_ids=x[:, T_pre:], past_key_values=past_base, use_cache=True).logits[0].float()
        past_base.crop(-n_decode)

    targets = x[0, T_pre + 1 :]
    l_ref = logits_ref[:-1]
    logp_ref = F.log_softmax(l_ref, dim=-1)
    p_ref = logp_ref.exp()
    ce_ref = float(F.nll_loss(logp_ref, targets).item())
    ppl_ref = math.exp(ce_ref)
    top1_ref = l_ref.argmax(dim=-1)
    print(f"  [Dense Reference] PPL={ppl_ref:.3f}, CE={ce_ref:.4f}", flush=True)

    def eval_arm(mode, key_bits=16, eps_res=0.05, tau_unif=1e-4):
        STATE["mode"], STATE["key_bits"], STATE["eps_res"], STATE["tau_unif"] = mode, key_bits, eps_res, tau_unif
        STATE["total_v_opened"] = []; STATE["cert_checks"] = 0; STATE["cert_violations"] = 0; STATE["cert_max_ratio"] = 0.0
        STATE["sinks_auto_opened"] = []; STATE["local512_opened"] = []; STATE["far_opened"] = []
        with torch.no_grad():
            logits_s = model(input_ids=x[:, T_pre:], past_key_values=past_base, use_cache=True).logits[0].float()
            past_base.crop(-n_decode)
        ls = logits_s[:-1]
        logp_s = F.log_softmax(ls, dim=-1)
        ce_s = float(F.nll_loss(logp_s, targets).item())
        kl_tok = (p_ref * (logp_ref - logp_s)).sum(dim=-1).clamp(min=0.0)
        kl_mean, kl_max = float(kl_tok.mean().item()), float(kl_tok.max().item())
        top1_acc = float((ls.argmax(dim=-1) == top1_ref).float().mean().item())
        v_rows_mean = float(np.mean(STATE["total_v_opened"]))
        v_frac = v_rows_mean / float(T_pre)
        map_oh = 0.0 if mode == "uniform_drop" else float(d + 1) / float(2 * seg_len)
        kv_ratio = float(key_bits) / 32.0 + 0.5 * v_frac + map_oh
        rec = {
            "mode": mode, "key_bits": key_bits,
            "eps_res": eps_res if mode == "s2ra" else None,
            "tau_unif": tau_unif if mode != "s2ra" else None,
            "ppl": round(math.exp(ce_s), 4), "dce": round(ce_s - ce_ref, 5),
            "kl_mean": round(kl_mean, 6), "kl_max": round(kl_max, 6),
            "top1_agree": round(top1_acc, 4),
            "v_rows_read_mean": round(v_rows_mean, 2), "v_skip_pct": round(100.0 * (1.0 - v_frac), 2),
            "logical_kv_ratio": round(kv_ratio, 4),
            "cert_checks": STATE["cert_checks"], "cert_violations": STATE["cert_violations"],
            "cert_max_ratio": round(STATE["cert_max_ratio"], 4),
        }
        if mode == "s2ra":
            rec["auto_sink4_open_pct"] = round(100.0 * float(np.mean(STATE["sinks_auto_opened"])), 2)
            rec["auto_local512_open_pct"] = round(100.0 * float(np.mean(STATE["local512_opened"])), 2)
            rec["auto_far_open_pct"] = round(100.0 * float(np.mean(STATE["far_opened"])), 2)
        print(
            f"  [{mode:12s} b={key_bits:2d} p={(eps_res if mode=='s2ra' else tau_unif):7.4f}] "
            f"KL={kl_mean:.5f} (max={kl_max:.4f}) dCE={ce_s-ce_ref:+.4f} Top1={top1_acc*100:5.1f}% | "
            f"V_rows={v_rows_mean:6.1f}/{T_pre} (skip={rec['v_skip_pct']:5.1f}%) KV={kv_ratio*100:4.1f}% | "
            f"viol={rec['cert_violations']}/{rec['cert_checks']} max_r={rec['cert_max_ratio']:.3f}",
            flush=True,
        )
        return rec

    runs = []
    for kb in (16, 8):
        for eps_r in (0.01, 0.02, 0.05, 0.10):
            runs.append(eval_arm("s2ra", key_bits=kb, eps_res=eps_r))
    for tau in (1e-4, 1e-3, 1e-2):
        runs.append(eval_arm("uniform_mmpa", key_bits=16, tau_unif=tau))
        runs.append(eval_arm("uniform_mmpa", key_bits=8, tau_unif=tau))
        runs.append(eval_arm("uniform_drop", key_bits=16, tau_unif=tau))

    for hk in ln_hooks:
        hk.remove()
    del model, past_base
    gc.collect()
    return {
        "model": model_name, "domain": domain, "n_total": n_total, "n_decode": n_decode,
        "seg_len": seg_len, "dense_ppl": round(ppl_ref, 4), "dense_ce": round(ce_ref, 5), "runs": runs,
    }


def main():
    exp1 = parse_completed_exp1(LOG_PATH)
    print(f"Parsed {len(exp1)} completed Exp 1 runs from {LOG_PATH}", flush=True)
    for e in exp1:
        print(f"  - {e['model']} | {e['domain']} | N={e['n_total']} ({len(e['runs'])} arm configs)", flush=True)
    exp1.append(run_qwen3_8k_lowram())
    exp2a = S.run_fmm_phase_diagram()
    exp2b = S.run_cotrained_low_dint_demo()
    res = {
        "exp1_closed_loop_s2ra": exp1,
        "exp2a_phase_diagram": exp2a,
        "exp2b_cotrained_low_dint": exp2b,
    }
    out_p = OUT_DIR / "e2e_cpu_suite.json"
    out_p.write_text(json.dumps(res, indent=2))
    print(f"\nSAVED COMPLETE UNIFIED E2E JSON -> {out_p}", flush=True)


if __name__ == "__main__":
    main()
