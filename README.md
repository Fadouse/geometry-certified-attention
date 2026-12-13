# The Geometry of Certified Softmax Attention

[![DOI](https://zenodo.org/badge/github/1493619524.svg)](https://doi.org/10.5281/zenodo.25115417)

**YanXin Li** · [Paper](paper/geometry_certified_attention.pdf) · [LaTeX](paper/geometry_certified_attention.tex) · [Reproduction](paper/BUILD.md)

How many local summaries must a query inspect to certify a softmax attention output?

A probe reads one row or one node's moments. On a dyadic grid with a prescribed cyclic tree, fixed dimensions, score scale and mixed degree $r$, the optimal deterministic budget is $\Theta(\min\{n,\varepsilon^{-d/p}\})$. With fixed per-input failure probability $0<\delta<1/2$, the optimal budget is $\Theta_\delta(\min\{n,\varepsilon^{-2d/(2p+d)}\})$. Here $p=r+1$ for bounded values and $p=r+2$ for Lipschitz values. Both lower bounds allow adaptive probes and public keys. The randomized algorithm proposes cells using their counts and mean keys, then estimates the numerator and denominator corrections from the same uniform within-cell draws.

On public grids, Theorem 10 gives the optimal tradeoff between the price of a whole summary and that of a row. For arbitrary public keys, Section 10 gives a polynomial real-arithmetic algorithm at fixed dimension that allows nested purchases and uncovered rows. In growing dimension, Theorem 12 proves NP-hardness even with three distinct scores.

- [Paper and vector figures](paper/) · Score geometry, certificates, the price of a summary relative to a row and the information in a public hierarchy.
- [Lean 4 proofs](paper/BUILD.md#lean) · Theorem statements, oracle implementations and the proof audit.
- [Numerical checks](verification/verify.py) · Dense comparisons, optimal recovery, hidden signs and exhaustive sampling tests.

Match the SHA-256 prefix in the paper with `python3 verification/verify.py --id`. Run `./paper/build.sh` to rebuild the PDF or `./verify_all.sh` for the core checks. The [pretrained-head checks](paper/BUILD.md#pretrained-heads) use pinned BERT-Tiny and SmolLM2-135M inputs.

[Previous release v1.0.0 · DOI 10.5281/zenodo.25115418](https://doi.org/10.5281/zenodo.25115418)
