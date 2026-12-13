#!/usr/bin/env python3
"""Causal long-context diagnostic. No remote code or generation is used."""
import argparse
from pathlib import Path

import numpy as np
import pyarrow.parquet as pq
from scipy.special import softmax
from tokenizers import Tokenizer

from heads import FILES, assets

MODEL = "https://huggingface.co/HuggingFaceTB/SmolLM2-135M/resolve/93efa2f097d58c2a74874c7e644dbc9b0cee75a2/"
INPUTS = {
    "smol.safetensors": (MODEL+"model.safetensors", "80521b40281d6ce74e35c9282c22539e75aa0ac8578892b2a59955ef78d55da1"),
    "smol-tokenizer.json": (MODEL+"tokenizer.json", "9ca9acddb6525a194ec8ac7a87f24fbba7232a9a15ffa1af0c1224fcd888e47c"),
    "smol-config.json": (MODEL+"config.json", "1d556eab73b69c7f11f64c557a2f9c6f440bd4c6b89bb2584a6b498c92603843"),
    "test.parquet": FILES["test.parquet"],
}
LAYERS = (1, 15, 30)
LENGTHS = (4096, 8192)
BLOCKS = 8


def blocks(path):
    text = pq.read_table(path/"test.parquet", columns=["text"])["text"].to_pylist()
    tok = Tokenizer.from_file(str(path/"smol-tokenizer.json"))
    ids = tok.encode("".join(text), add_special_tokens=False).ids
    return np.array(ids[:BLOCKS*max(LENGTHS)]).reshape(BLOCKS, -1)


def forward(path):
    """Capture post-RoPE queries and keys. Check the two causal prefix outputs after projection."""
    import torch
    from safetensors.torch import load_file
    from transformers.models.llama.modeling_llama import LlamaConfig, LlamaModel, apply_rotary_pos_emb

    torch.set_num_threads(4)
    cfg = LlamaConfig.from_json_file(str(path/"smol-config.json"))
    cfg._attn_implementation = "sdpa"
    net = LlamaModel(cfg).eval().float()
    net.load_state_dict({k.removeprefix("model."): v for k, v in load_file(path/"smol.safetensors").items()})
    ids = blocks(path)
    assert ids.shape == (BLOCKS, 8192)
    last = [n-1 for n in LENGTHS]
    batch = {}

    def capture(attn, args, kw, output):
        h = kw["hidden_states"]
        def proj(linear):
            return linear(h).view(1, len(ids[0]), -1, 64).transpose(1, 2)
        q, k = apply_rotary_pos_emb(proj(attn.q_proj), proj(attn.k_proj), *kw["position_embeddings"])
        q = q[0, :, last] * attn.scaling
        k, v = k[0], proj(attn.v_proj)[0]
        for j, n in enumerate(LENGTHS):
            # Independent dense causal check, including the mapping from query to KV head.
            probs = torch.einsum("ghd,gnd->ghn", q[:, j].reshape(3, 3, 64).double(),
                                 k[:, :n].double()).softmax(-1)
            y = torch.einsum("ghn,gnd->ghd", probs, v[:, :n].double()).reshape(-1)
            torch.testing.assert_close(attn.o_proj(y.float()), output[0][0, n-1], rtol=2e-4, atol=2e-4)
        batch[attn.layer_idx+1] = (q.numpy(), k.numpy(), v.numpy())

    for layer in LAYERS:
        net.layers[layer-1].self_attn.register_forward_hook(capture, with_kwargs=True)
    for i, seq in enumerate(ids):
        batch.clear()
        with torch.inference_mode():
            net(torch.tensor(seq[None, :]), use_cache=False)
        assert set(batch) == set(LAYERS)
        print(f"Block {i+1}/{len(ids)} matched both dense prefix outputs at all three layers.", flush=True)
        yield dict(batch)


def measure(q, k, v, size=128):
    """Rows of the result correspond to the three queries sharing this KV head."""
    from heads import affine_risks, partition, radius
    from scipy.special import logsumexp

    q, k, v = [x.astype(np.float64) for x in (q,k,v)]
    n = len(k)
    cells = partition(k, int(np.log2(n//size)))
    assert cells.shape == (n//size, size)
    score = q @ k.T
    p = softmax(score, axis=1)
    cap = (n//size) * (k.shape[1]+1)
    tail = 1-np.cumsum(np.sort(p,axis=1)[:, ::-1],axis=1)
    raw = tail[:, cap-1]
    risk = np.zeros(len(q))
    for I in cells:
        weights = softmax(score[:,I], axis=1)
        local = affine_risks(k[I], weights)
        mass = p[:,I].sum(axis=1)
        risk += mass*local
    match = (tail>risk[:,None]).sum(axis=1)+1
    assert np.min(abs(tail-risk[:,None]))>2e-7
    assert np.array_equal(match>cap,risk<raw)

    # Half the budget buys one summary per parent. The rest buys the global top rows.
    raw_set = np.zeros_like(p,dtype=bool)
    best = np.argsort(-p,axis=1,kind="stable")[:, :cap//2]
    raw_set[np.arange(len(q))[:,None],best] = True
    mixed = np.zeros(len(q))
    for parent in cells.reshape(-1,2*size):
        for j in range(len(q)):
            U = parent[~raw_set[j,parent]]
            if len(U)==0:
                continue
            if len(U)<=k.shape[1]+1:
                F = np.column_stack((np.ones(len(U)),k[U]))
                assert np.linalg.matrix_rank(F)==len(U)
                z = np.linalg.lstsq(F,p[j,U],rcond=None)[0]
                assert np.sum(abs(F@z-p[j,U])) < 1e-7
                continue
            weights = softmax(score[j,U])[None,:]
            mixed[j] += p[j,U].sum()*affine_risks(k[U],weights)[0]
    assert (mixed <= tail[:,cap//2-1]+2e-7).all()

    # The first-order certificate needs only the first two score moments and key radius.
    mu = score[:,cells].mean(2)
    x = score[:,cells]-mu[...,None]
    var = np.mean(x*x, axis=2)
    rho = np.array([radius(k[I]) for I in cells])
    t = np.minimum(np.linalg.norm(q,axis=1)[:,None]*rho, np.sqrt((size-1)*var))
    assert (t>0).all() and (var>0).all()
    hi = np.logaddexp(-var/t+2*np.log(t),t+np.log(var))-np.log(t*t+var)
    log_u = np.log(size)+logsumexp(mu+hi,axis=1)
    bound = -np.expm1(np.log(size)+logsumexp(mu,axis=1)-log_u)
    w = np.exp(mu+np.log(size)-log_u[:,None])
    estimate = np.einsum("ac,aci,cij->aj",w,1+x,v[cells])/size
    err = np.linalg.norm(p@v-estimate,axis=1)/np.max(np.linalg.norm(v,axis=1))
    assert (err<=bound+1e-10).all() and (risk<=bound+2e-7).all()
    assert ((risk>=-1e-9)&(risk<=1+1e-9)).all()
    return np.stack((risk,raw,bound,err,1/(p*p).sum(1),match,mixed),axis=1)


def diagnostic(batch):
    by_layer = []
    for layer in LAYERS:
        q,k,v = batch[layer]
        by_length = []
        for j,n in enumerate(LENGTHS):
            by_length.append(np.vstack([measure(q[3*h:3*h+3,j],k[h,:n],v[h,:n])
                                        for h in range(3)]))
        by_layer.append(np.stack(by_length))
    return np.stack(by_layer)


def rows(batches):
    for b,batch in enumerate(batches,1):
        result = diagnostic(batch)
        for l,layer in enumerate(LAYERS):
            for j,n in enumerate(LENGTHS):
                for h,x in enumerate(result[l,j],1):
                    yield (b,layer,n,h,*x)


def check(data):
    expected = np.loadtxt(Path(__file__).with_suffix(".csv"),delimiter=",",skiprows=1)
    assert data.shape == expected.shape == (432,11)
    np.testing.assert_array_equal(data[:,[0,1,2,3,9]],expected[:,[0,1,2,3,9]])
    np.testing.assert_allclose(data[:,4:9],expected[:,4:9],rtol=2e-5,atol=3e-6)
    np.testing.assert_allclose(data[:,10],expected[:,10],rtol=2e-5,atol=3e-6)
    from verify import check_context
    check_context(data)
    for layer in LAYERS:
        for n in LENGTHS:
            y = data[(data[:,1]==layer)&(data[:,2]==n)]
            assert len(y)==72
            print(layer,n,"medians (moments, raw, mixed, effective count)",
                  np.median(y[:,[4,5,10,8]],axis=0), "moment wins", np.sum(y[:,4]<y[:,5]))
    print("Verified all 432 paired comparisons, including the mixed allocation.")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory",type=Path)
    parser.add_argument("--fetch",action="store_true",help="fetch missing inputs and verify SHA-256")
    args = parser.parse_args()
    assets(args.directory,args.fetch,INPUTS)
    check(np.array(list(rows(forward(args.directory)))))
