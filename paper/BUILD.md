# Reproducing the paper

Run the commands from the repository root. To match the proof and numerical sources to a paper, compare the first 16 digits of the following output with the SHA-256 prefix at the end of the manuscript.

```sh
python3 verification/verify.py --id
```

The digest covers the Lean sources and dependency pins, the numerical and figure scripts, their requirements, the measured CSV and `verify_all.sh`. It hashes a list of file digests and relative paths in sorted order. The PDF and LaTeX are outside that list.

## Paper

```sh
./paper/build.sh
```

This offline build uses pdfLaTeX, BibTeX and the eleven vector figures. It runs in a temporary directory and writes `paper/geometry_certified_attention.pdf`. Use TeX Live with AMS, mathtools, natbib, graphics, microtype, booktabs, enumitem, algorithms, algorithmicx, xcolor, hyperref and etoolbox.

[The manuscript](geometry_certified_attention.tex) uses the official [JMLR style](https://github.com/JmlrOrg/jmlr-style-file) in `preprint` mode. The first page shows the author and the CC BY 4.0 license without journal publication details.

## Numerical checks and figures

```sh
python3 -m pip install -r verification/requirements.txt
python3 verification/verify.py
python3 verification/make_math_figures.py
```

The numerical tests compare estimates with dense attention, check the sign cancellations and cell masses, and reproduce the depths, scalar counts and error bounds in Table 3. Independent primal and dual linear programs verify the one-leaf test and the displayed digits in Table 2. A sweep over the circle plus the two special slopes checks Proposition 8. For Theorem 9 we enumerate all ordered samples on small grids and all 256 sign assignments in an adaptive two-probe example. For the linear example in Figure 8(b), `root_test` checks that the two inputs have identical first-order summaries, distinct value second moments and the predicted output gap. For Figure 7(b), `median_bound` verifies the finite line comparison and checks 4,097 directions at each of the four configurations resolved by the median bound. The counts in Section 9.1 are checked by `probe_cost`. The `prices` and `hierarchy_code` tests check Theorem 10 on small grids and recover an encoded table from sibling identities alone. The `mixed_recovery` test solves both linear programs with added row indicators and again on the unread rows. The `endpoint_sizes` test attains the score endpoints on eight and 128 rows. The `context_table` test checks all comparisons in Section 9.2 directly from the accompanying CSV. The `allocation` test checks the four-row counterexample. It also compares enumeration of row bases and combination of the child risks against exhaustive linear programs, including rank-deficient cells. The `nested_purchases` test compares the unrestricted tree recursion with exhaustive linear programs on two trees for all count pairs costing at most four. The `selection_gap` test enumerates all 16 subsets of the four distinct positive triples on four variables. It solves rational interpolation problems using integer elimination, verifies the recovered assignments, then independently checks the selected sets with primal and dual linear programs on the softmax weights. The main numerical seed is 25115418, the two-resolution test uses 109 and the mixed recovery test uses 2765.

The figure script uses Matplotlib's LaTeX backend, including the TeX packages type1cm, cm-super and underscore. It checks label bounds and overlaps. Pass any subset of `support schatten bennett recovery tree transcript resolution sampling prices context selection` to redraw individual figures. The 9.6-point labels on the 6.3-inch canvases print at over 9 points in the 6-inch JMLR column.

## Pretrained heads

To reproduce Table 4, install the numerical dependencies above and run

```sh
python3 -m pip install pyarrow==18.1.0 safetensors==0.6.2 tokenizers==0.21.4
export HEADS_DIR="$PWD/lean/.lake/heads"
python3 verification/heads.py "$HEADS_DIR" --fetch
```

[The script](../verification/heads.py) pins revisions and SHA-256 hashes for the [BERT-Tiny weights and vocabulary](https://huggingface.co/google/bert_uncased_L-2_H-128_A-2/tree/30b0a37ccaaa32f332884b96992754e246e48c5f) and [WikiText-2 raw test split](https://huggingface.co/datasets/Salesforce/wikitext/tree/b08601e04326c79dfdd32d625aee71d232d685c3/wikitext-2-raw-v1). Omit `--fetch` for offline runs. It uses float64 for the embeddings and both first-layer heads. It checks the rank of each root, half-block and leaf by SVD and verifies recovery by column-pivoted QR at depths 1 and 4. The 8,192 root linear programs use orthonormal coordinates for the feature space. The script checks the affine fit and dual witness to within $10^{-7}$, verifies all three certificates per query and compares both panels of Table 4 to the manuscript. Setting `HEADS_DIR` adds this offline check to `./verify_all.sh`.

### Long causal contexts

Use a separate directory for the long-context check. The eleven figures redraw offline from their equations and the reported measurements in [context.csv](../verification/context.csv).

```sh
python3 -m pip install torch==2.8.0 transformers==4.55.4 pyarrow==18.1.0 safetensors==0.6.2 tokenizers==0.21.4
export CONTEXT_DIR="$PWD/lean/.lake/context"
python3 verification/context.py "$CONTEXT_DIR" --fetch
```

[context.py](../verification/context.py) pins the [SmolLM2-135M base checkpoint](https://huggingface.co/HuggingFaceTB/SmolLM2-135M/tree/93efa2f097d58c2a74874c7e644dbc9b0cee75a2) and the same test corpus by revision and SHA-256. Remove `--fetch` to run offline. Setting `CONTEXT_DIR` adds this check to `./verify_all.sh`. The script reads the raw text in test order, concatenates the strings without separators, tokenizes once without special tokens and takes the first eight disjoint blocks of 8,192 tokens. Positions restart at zero in each block.

The local Transformers forward pass uses float32 on CPU in evaluation mode. The test recomputes both final-position outputs in layers 1, 15 and 30 by direct causal softmax and the output projection. Each KV head serves three query heads. The diagnostics use float64 on the post-rotation queries and keys. For each of 432 block, layer, prefix and head combinations, the script checks the optimal raw-row tail, the first matching raw budget and the certificate against the actual output. Column `k_match` is a total row count, divided by the cell count in Figure 10. These are repeated measurements on shared prefixes and weights.

The `affine` column uses 20,736 fits on 128-row cells. The exploratory `mixed` column uses 10,368 fits on the unread subsets of their 256-row parents after buying the globally heaviest rows with half the budget. The script checks primal and dual solutions for the overdetermined problems. On nonempty subsets with at most 65 rows, it checks full row rank and the interpolation residual. The three risks use globally normalized weights and worst-case bounded values. Prices apply separately to each query head. The fixed half split does not run the basis enumeration. The `error` column instead uses the observed values in the first-order estimator.

## Lean

Install Elan. The toolchain and Mathlib revisions are pinned in `lean/`. Fetch the compiled dependencies on the first run.

```sh
(cd lean && lake exe cache get Mathlib)
./verify_all.sh
```

The full check runs the numerical tests, redraws the figures, rebuilds the PDF and audits the Lean library. Set `PYTHON` to select an interpreter. For proofs alone, run

```sh
(cd lean && lake build CertifiedAttention && lake env lean CertifiedAttention/AxiomCheck.lean)
```

| Result | Lean entry points | Statement checked |
|---|---|---|
| Theorem 1 | [Canonical](../lean/CertifiedAttention/Canonical.lean) · [Spectrum](../lean/CertifiedAttention/Spectrum.lean) | Nuclear floor, attaining law, both expected-loss minima and simultaneous optimizers |
| Section 2.1 | [Cube](../lean/CertifiedAttention/Cube.lean) · [Grid](../lean/CertifiedAttention/Grid.lean) | Simultaneous optimum for average and worst squared widths on a grid and the exact uniform score variance |
| Lemma 2 | [Bennett](../lean/CertifiedAttention/Bennett.lean) · [Sharp](../lean/CertifiedAttention/Sharp.lean) | Sharp endpoints over all Borel probability laws (`extrema`), zero variance (`mass_zero`) and cubic width with explicit fourth-order error |
| Theorem 3 | [Attention](../lean/CertifiedAttention/Attention.lean) · [Level](../lean/CertifiedAttention/Level.lean) | Both certificates against dense attention on a finite partition with unequal cell sizes |
| Corollary 4 | [Minimax](../lean/CertifiedAttention/Minimax.lean) · [SymmetricRisk](../lean/CertifiedAttention/SymmetricRisk.lean) · [Isotropic](../lean/CertifiedAttention/Isotropic.lean) · [Axis](../lean/CertifiedAttention/Axis.lean) | Duality, arbitrary decoders, the median formula with ties and the sharp isotropic bound |
| Theorem 6 | [Tree](../lean/CertifiedAttention/Tree.lean) · [Program](../lean/CertifiedAttention/Program.lean) · [Peak](../lean/CertifiedAttention/Peak.lean) · [Optimal](../lean/CertifiedAttention/Optimal.lean) · [Ambient](../lean/CertifiedAttention/Ambient.lean) | Algorithm 1, equivalence to uniform approximation, adaptive lower bounds and matching minimax rates for both classes, including zero padding |
| Corollary 7 | [Sandwich](../lean/CertifiedAttention/Sandwich.lean) · [Leading](../lean/CertifiedAttention/Leading.lean) · [ZeroRead](../lean/CertifiedAttention/ZeroRead.lean) | Optimal zero-read bounds, the common quadratic coefficient, finite-grid thresholds and the adaptive raw-read lower bound |
| Section 5.2 | [Slice](../lean/CertifiedAttention/Slice.lean) | The finite line comparison (`line`), uniform median bound (`bound`), gain in the exponent (`gain`) and zero-read guarantee on the truncated tree (`certified`) |
| Proposition 8 | [Planar](../lean/CertifiedAttention/Planar.lean) · [PlanarRisk](../lean/CertifiedAttention/PlanarRisk.lean) | Median in every direction, exact quadratic coefficient, maximizing slope and explicit uniform fourth-order error for the full tree |
| Theorem 9 | [Ratio](../lean/CertifiedAttention/Ratio.lean) · [Control](../lean/CertifiedAttention/Control.lean) · [RandomProgram](../lean/CertifiedAttention/RandomProgram.lean) · [PrivateSampling](../lean/CertifiedAttention/PrivateSampling.lean) · [RandomRate](../lean/CertifiedAttention/RandomRate.lean) | Two unbiased corrections, the clipped ratio bound, the two batches on regular trees, and matching fixed-confidence rates on grids |
| Theorem 10 | [PriceRate](../lean/CertifiedAttention/PriceRate.lean) · [PriceUpper](../lean/CertifiedAttention/PriceUpper.lean) · [PriceLower](../lean/CertifiedAttention/PriceLower.lean) | `Price.matching` for both classes, both confidence models, all prices at least one, all dyadic grids and arbitrary zero padding |
| Proposition 11 | [MenuGrid](../lean/CertifiedAttention/MenuGrid.lean) · [Menu](../lean/CertifiedAttention/Menu.lean) · [Coding](../lean/CertifiedAttention/Coding.lean) · [Hierarchy](../lean/CertifiedAttention/Hierarchy.lean) | A finite menu lower bound, truncation, the sibling relation, the table bit count and the uniform error with no probes |
| Theorem 12 | [SelectionData](../lean/CertifiedAttention/SelectionData.lean) · [SelectionGap](../lean/CertifiedAttention/SelectionGap.lean) | Actual logits, exact change of coordinates, assignment recovery, zero risk and the inverse-linear gap for any fixed purchase |

For Section 9.2, [Mixed](../lean/CertifiedAttention/Mixed.lean) proves the recovery formula with arbitrary fixed features and additional individual rows (`optimal`). The bounds `raw` and `adaptive_raw` give the unseen mass for a chosen set and for the zero transcript of an adaptive strategy.

For Section 10, [Trimmed](../lean/CertifiedAttention/Trimmed.lean) proves the nearest-zero argument (`improve`), the existence of a small determining set (`small_basis`), optimal selection by residuals for a joint minimizer (`select_rows`) and the four-key gap (`attention_gap`). [Plans](../lean/CertifiedAttention/Plans.lean) characterizes a local cost entry (`cell_iff`) and proves the two-count recursion for partitions into tree nodes (`table_iff`). [Nested](../lean/CertifiedAttention/Nested.lean) gives a common finite list of coefficients (`dictionary`) and the dynamic program for arbitrary fixed purchases (`optimal`). Each offer adds an unrestricted coefficient to the inherited one. The proof tracks exactly the rows that still depend on that inherited coefficient. The paper counts arithmetic operations separately.

For Theorem 12, `Gap.reduction` proves the decision equivalence for the constructed public keys and scalar values. `Gap.any_purchase` allows arbitrary even side observations and any non-root support of at most half the rows rounded up. `Gap.exact_root` and `Gap.affordable` give the converse and the budget. The source problem's NP-completeness is the cited result of Moore and Robson. The encoding size and bit complexity are argued in the paper.

For Theorem 9, [Resample](../lean/CertifiedAttention/Resample.lean) and [RandomLower](../lean/CertifiedAttention/RandomLower.lean) analyze the unseen signs after an adaptive run. [Amplify](../lean/CertifiedAttention/Amplify.lean) and [RandomGrid](../lean/CertifiedAttention/RandomGrid.lean) cover every fixed $0<\delta<1/2$ under a uniform budget over seeds. The final statements are `Random.bounded` and `Random.lipschitz` in `RandomRate.lean`.

For Theorem 10, [Tariff](../lean/CertifiedAttention/Tariff.lean) converts a reply into the signs that determine it, and [BoxOracle](../lean/CertifiedAttention/BoxOracle.lean) implements this reduction for actual node and singleton replies. [Boxes](../lean/CertifiedAttention/Boxes.lean) and [BoxSmooth](../lean/CertifiedAttention/BoxSmooth.lean) separate the cancellation and window scales. [Coarse](../lean/CertifiedAttention/Coarse.lean) and [Fine](../lean/CertifiedAttention/Fine.lean) buy the Taylor term, anchor correction and optional samples. [PriceScale](../lean/CertifiedAttention/PriceScale.lean) doubles the paper's exponent $b$ to use natural powers throughout the feasibility test.

For Proposition 11, `Menu.lower` handles any finite family of menus of aligned dyadic nodes. [MomentCode](../lean/CertifiedAttention/MomentCode.lean) encodes a table of vector moments. `Code.zero_reads` controls the uniform error and `Code.precision` chooses the degree and precision. In [Hierarchy](../lean/CertifiedAttention/Hierarchy.lean), `coords` and `capacity` partition the labelled grid into disjoint four-row blocks. `extract_layout` reads the order of the last two splits from equality of the parent labels. `Code.grid_rate` combines these steps for a single encoder and all queries on the zero-padded grid. Here the two axes split last are numbered 1 and 2.

[Tiled](../lean/CertifiedAttention/Tiled.lean) lifts the median formula to the entire grid for any fixed query. [NodeRisk](../lean/CertifiedAttention/NodeRisk.lean) proves the exact one-leaf test for the full oracle, including ancestors, second moments and value radii (`fixed_query`, `zero_read_iff`). [Examples](../lean/CertifiedAttention/Examples.lean) proves the symmetric-score counterexample and the diagonal comparisons with the quartet bound, including equality at $a=4$ and strict separation at $a=8$ for positive scale.

For the comparison in Section 5, `Cube.variance_ratio` gives $\theta_{\rm cube}^2/\sigma_C^2$ and `Bennett.relative_error` in [Sharp](../lean/CertifiedAttention/Sharp.lean) bounds $|1-\exp(-B(\theta))-\sigma_C^2/2|$ by $5\theta^3/4$ for $0<\theta\le1$.

[Peak](../lean/CertifiedAttention/Peak.lean) gives the factor $\psi$ for the adaptive tree and raw-read bounds. [Boundaries](../lean/CertifiedAttention/Boundaries.lean) proves the single-probe guarantee for growing degree (`growing_degree`), exact recovery from a two-key summary (`exact_pair`) and the projection and tree conditions in Section 9. It also proves the constant-value example after Theorem 3 (`constant_values`), the symmetric mass bound (`symmetric_mass`), and exact reconstruction and zero risk at full row rank (`full_row_rank`, `zero_risk`). The scalar count at full row rank is `mixed_size`. The ranks of the pretrained heads are numerical measurements.

For Figure 7(b), [Slice](../lean/CertifiedAttention/Slice.lean) also proves the two inequalities at the plotted tolerance without rounding (`planar_quarter`, `above_half`). For Figure 8(b), [Boundaries](../lean/CertifiedAttention/Boundaries.lean) implements the one-probe test using the actual degree-one reply (`coordinate_gap`, `coordinate_test`). With only the two mandatory arrays, `root_pair` proves the exact output separation on grids with a multiple of four points per axis.

The code uses a permutation for finite central symmetry and product measures for independent laws. The deterministic upper algorithm needs only the two arrays and counts. In the lower bounds the keys are public, so the key radii are known. Grid dimensions are written as `d+1` in the main lower bound and `d+2` for quartets. In Corollary 7 the leaf side is `2*m` and the number of leaves per axis is `o`, so the local score scale is `β/o`.

[The audit](../lean/CertifiedAttention/AxiomCheck.lean) checks that every proof module is imported and rejects axiom dependencies outside `propext`, `Classical.choice` and `Quot.sound`. The plots and tables use separate numerical checks.

For an independent check after building, [Replay.lean](../lean/Replay.lean) exports the proof dependencies to a temporary file and runs Nanoda and `leanchecker-paranoid`. This requires `leanexport` and both checkers on the Lake environment's path.

```sh
(cd lean && lake env lean --run Replay.lean)
```
