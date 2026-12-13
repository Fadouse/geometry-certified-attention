#!/usr/bin/env python3
"""Reproduce the first-layer BERT-Tiny diagnostic without downloading executable code."""
import argparse
from hashlib import sha256
from pathlib import Path
from urllib.request import urlopen

import numpy as np
import pyarrow.parquet as pq
from safetensors.numpy import load_file
from scipy.linalg import lstsq
from scipy.optimize import linprog
from scipy.special import logsumexp, softmax
from tokenizers import BertWordPieceTokenizer

MODEL = "https://huggingface.co/google/bert_uncased_L-2_H-128_A-2/resolve/30b0a37ccaaa32f332884b96992754e246e48c5f/"
DATA = "https://huggingface.co/datasets/Salesforce/wikitext/resolve/b08601e04326c79dfdd32d625aee71d232d685c3/"
FILES = {
    "model.safetensors": (MODEL+"model.safetensors", "7fb69ad9f6866d8983183c930e33828f326470bf6ad8bbb2ad4ed957a92e9414"),
    "vocab.txt": (MODEL+"vocab.txt", "07eced375cec144d27c900241f3e339478dec958f92fddbc551f295c992038a3"),
    "test.parquet": (DATA+"wikitext-2-raw-v1/test-00000-of-00001.parquet", "5f1bea067869d04849c0f975a2b29c4ff47d867f484f5010ea5e861eab246d91"),
}


def assets(path, fetch, files=FILES):
    for name,(url,digest) in files.items():
        f = path/name
        if fetch and not f.exists():
            path.mkdir(parents=True, exist_ok=True)
            with urlopen(url, timeout=300) as stream:
                content = stream.read()
            if sha256(content).hexdigest() != digest:
                raise ValueError(f"Unexpected download for {name}")
            f.write_bytes(content)
        if sha256(f.read_bytes()).hexdigest() != digest:
            raise ValueError(f"Checksum mismatch for {name}")


def sequences(path):
    tok = BertWordPieceTokenizer(str(path/"vocab.txt"),lowercase=True)
    ids = []
    for text in pq.read_table(path/"test.parquet", columns=["text"])["text"].to_pylist():
        ids.extend(tok.encode(text,add_special_tokens=False).ids)
        if len(ids) >= 32*126:
            break
    return np.pad(np.array(ids[:32*126]).reshape(32,126), ((0,0),(1,1)),
                  constant_values=(tok.token_to_id("[CLS]"),tok.token_to_id("[SEP]")))


def projections(weights, ids):
    """Word, segment and position embeddings, LayerNorm, then the first Q/K/V maps."""
    E = "bert.embeddings."
    x = (weights[E+"word_embeddings.weight"][ids] + weights[E+"token_type_embeddings.weight"][0]
         + weights[E+"position_embeddings.weight"][:len(ids)])
    h = (x-x.mean(1,keepdims=True))/np.sqrt(x.var(1,keepdims=True)+1e-12)
    h = h*weights[E+"LayerNorm.weight"]+weights[E+"LayerNorm.bias"]

    def linear(name):
        key = "bert.encoder.layer.0.attention.self."+name
        return h@weights[key+".weight"].T+weights[key+".bias"]

    return np.stack([linear("query")/8,linear("key"),linear("value")]).reshape(3,len(ids),2,64)


def radius(x):
    return np.linalg.norm(x-x.mean(0),axis=1).max()


def features(k):
    return np.column_stack((np.ones(len(k)),k))


def relative_tolerance(F):
    return np.finfo(F.dtype).eps*max(F.shape)


def check_recovery(k,v):
    """Numerical rank by SVD. Check reconstruction separately by pivoted QR."""
    F = features(k)
    s = np.linalg.svdvals(F)
    rank = np.count_nonzero(s > relative_tolerance(F)*s[0])
    assert rank == len(k)
    recovered,_,r,_ = lstsq(F.T,F.T@v,cond=relative_tolerance(F),lapack_driver="gelsy")
    err = np.linalg.norm(recovered-v,axis=1).max()/np.linalg.norm(v,axis=1).max()
    assert r == rank and err < (1e-10 if len(k)==64 else 1e-13)
    return err


def affine_risks(k,p):
    """Eq. (9) per query. Check dual witnesses and affine fits against one another."""
    F = features(k)
    U,s,_ = np.linalg.svd(F,full_matrices=False)
    assert np.count_nonzero(s>relative_tolerance(F)*s[0])==F.shape[1]
    # Orthonormal coordinates avoid poor scaling of the key features.
    b = np.zeros(F.shape[1])
    risks = []
    for row in p:
        lp = linprog(-row,A_eq=U.T,b_eq=b,bounds=(-1,1),method="highs-ds",
                     options={"primal_feasibility_tolerance":1e-9,
                              "dual_feasibility_tolerance":1e-9})
        if not lp.success:
            raise ValueError(lp.message)
        w = lp.x - U@(U.T@lp.x)
        w /= max(1.,np.max(np.abs(w)))
        lower = row@w
        upper = np.abs(row+U@lp.eqlin.marginals).sum()
        assert np.abs(F.T@w).max()<1e-10 and abs(upper-lower)<1e-7
        risks.append((lower+upper)/2)
    return np.array(risks)


def partition(k, depth):
    groups = [np.arange(len(k))]
    for _ in range(depth):
        children = []
        for I in groups:
            axis = np.argmax(np.ptp(k[I],axis=0))
            children.extend(np.split(I[np.lexsort((I,k[I,axis]))],2))
        groups = children
    return np.array(groups)


def measure(q,k,v):
    s = q@(k-k.mean(0)).T
    sv = np.linalg.svdvals(s)
    reff = sv.sum()**2/(sv@sv)
    qnorm = np.linalg.norm(q,axis=1)
    cells = partition(k,4)
    reconstruction = [max(check_recovery(k[I],v[I]) for I in level)
                      for level in (partition(k,1),cells)]
    scores = s[:,cells]
    center = scores.mean(2)
    X = scores-center[:,:,None]
    var = (X*X).mean(2)
    rho = np.array([radius(k[I]) for I in cells])
    rv = np.array([radius(v[I]) for I in cells])
    M = np.linalg.norm(v,axis=1).max()
    a = np.minimum(qnorm[:,None]*rho,np.sqrt((cells.shape[1]-1)*var))

    def endpoint(t):
        safe = np.where(t!=0,t,1.)
        logz = (np.logaddexp(-var/safe+2*np.log(abs(safe)),t+np.log(np.maximum(var,1e-300)))
                - np.log(safe**2+var))
        return np.where(var>0,logz,0.)

    log_lo,log_hi = endpoint(-a),endpoint(a)
    log_A = np.log(cells.shape[1])+center
    log_U = logsumexp(log_A+log_hi,axis=1)
    log_Z = logsumexp(s,axis=1)
    log_base = logsumexp(log_A,axis=1)
    assert (log_Z <= log_U+1e-11).all()
    p = softmax(s,axis=1)
    truth = p@v
    vbar = v[cells].mean(1)
    mixed = np.einsum("icj,cjk->ick",X,v[cells])/cells.shape[1]
    mean_only = softmax(center,axis=1)@vbar  # all leaves have the same size

    def error(est):
        return np.linalg.norm(truth-est,axis=1)/M

    def certified(est,bound):
        err = error(est)
        assert (err <= bound+1e-11).all()
        return np.median(err),np.median(bound)

    def first(log_den):
        w = np.exp(log_A-log_den[:,None])
        est = np.einsum("ic,ick->ik",w,mixed+vbar)
        return certified(est,-np.expm1(log_base-log_den))

    w = np.exp(log_A-log_U[:,None])
    hi = np.exp(log_hi)
    est = np.einsum("ic,ick->ik",w,mixed+hi[:,:,None]*vbar)
    bound = (w*(2*(hi-np.exp(log_lo))+rv/M*np.expm1(log_hi))).sum(1)
    geom = [reff,np.median(qnorm)*radius(k),np.median(rho)/radius(k),np.median(rv),
            np.median(rv)/radius(v),np.median(affine_risks(k,p))]
    estimates = [np.median(error(mean_only)),*first(log_U),*first(log_Z),*certified(est,bound)]
    return geom,estimates,reconstruction


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory",type=Path)
    parser.add_argument("--fetch",action="store_true",help="fetch missing inputs and verify SHA-256")
    args = parser.parse_args()
    assets(args.directory, args.fetch)
    weights = {k:v.astype(float) for k,v in load_file(args.directory/"model.safetensors").items()}
    seq = sequences(args.directory)
    runs = [[measure(*head) for head in projections(weights,x).transpose(2,0,1,3)] for x in seq]
    paper = (Path(__file__).resolve().parents[1]/"paper"/"geometry_certified_attention.tex").read_text()
    assert len(runs)==32 and len(runs[0])==2
    for h in range(2):
        geom,est,err = [np.array(t) for t in zip(*(run[h] for run in runs))]
        print(f"Head {h+1}: full row rank in 64 halves and 512 leaves.")
        print("Worst relative reconstruction errors at depths 1 and 4",err.max(0))
        for row in [np.median(geom,axis=0),np.median(est,axis=0)]:
            line = " & ".join([str(h+1),*[f"{v:.3f}" for v in row]])
            print(line)
            assert line in paper, line


if __name__ == "__main__":
    main()
