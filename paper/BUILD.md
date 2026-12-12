# Build and verification notes

## Manuscript

From the directory containing `geometry_certified_attention.tex`, run:

```sh
./build.sh
```

This runs pdfLaTeX, BibTeX, and pdfLaTeX twice more with `TZ=UTC`, `SOURCE_DATE_EPOCH=1796860800` and `FORCE_SOURCE_DATE=1`. Use TeX Live with Latin Modern, `microtype`, `algorithm`, `algpseudocode` and the standard AMS packages. The bibliography is generated from `references.bib`. The supplied vector figures are included at print size. No shell escape, network, Lean, Python, stored `.bbl` or GPU is needed to build the PDF. The fixed epoch controls metadata, not the dates of the experiments. Byte identity across build directories assumes the same TeX distribution and fonts.

## Figures

| File under `figures/` | In the PDF | Theorem | Content |
|---|---|---:|---|
| `fig0_dichotomy.pdf` | Figure 1 | 1–12 | Map of the paper: masses against means, barrier and two escapes |
| `fig1_gibbs_transition.pdf` | Figure 2 | 1 | Free energies and participation exponent |
| `fig2_schatten_floor.pdf` | Figure 3 | 3 | Envelopes, principal-axis law and RMS floor |
| `fig3_bennett_bracket.pdf` | Figure 4 | 4 | Contact quadratics and cubic width |
| `fig4_rope_dephasing.pdf` | Figure 5 | 5 | Phasor circle and rotary dephasing |
| `fig5_nuclear_trap.pdf` | Figure 6 | 6 | Frobenius energy and nuclear mass |
| `fig6_tilt_collapse.pdf` | Figure 7 | 7 | Tilt, Kish fraction and KL |
| `fig7_frozen_l2.pdf` | Figure 8 | 9 | Ordinary and squared mass after top reads |
| `fig8_rmsnorm_projection.pdf` | Figure 9 | 10 | Radial and tangential perturbations |
| `fig9_manifold_crossover.pdf` | Figure 10 | 12 | Score shells, lattice thresholds and measured exponents |

File names are numbered from zero; the PDF numbers the same ten figures from one. In the original workspace, `python3 make_math_figures.py` regenerates all ten figures; `python3 make_math_figures.py f0` or `f9` regenerates just `fig0_dichotomy` or `fig9_manifold_crossover` (the argument follows the file name). The generator uses NumPy, Matplotlib with LaTeX, and Poppler's `pdftoppm`; it checks that no label leaves the canvas or overlaps another, and its output is byte-identical from run to run. `fig7` uses a seeded Gaussian simulation. `fig9` also uses SciPy, the local stress-test code and output, and `../results_theory_v2/e2e_cpu_suite.json`. `fig0` prints theorem and section numbers and three measured lines: it checks the numbers against `geometry_certified_attention.aux` when that file is present, and reads the measurements (floor and spread ranges, skipped value shares at tolerance 0.05, the exponents at `d = 2` and `d = 24`) from `../results_theory_v2/dir1_results.json` and `e2e_cpu_suite.json`, the sources of Tables 2 and 3. These regeneration inputs are not needed for the source archive's offline build.

## Lean 4

The Lean sources and pinned toolchain and dependency manifest are in `lean_proofs/`. With Elan on `PATH`:

```sh
export PATH="$HOME/.elan/bin:$PATH"
cd lean_proofs
lake exe cache get                      # first setup only: fetch Mathlib build products
lake build CertifiedAttention
lake env lean CertifiedAttention/AxiomCheck.lean
```

With Lean and the project dependencies already cached, the last two commands suffice. The audit prints the dependencies of all 298 named theorems. Each uses only `propext`, `Classical.choice`, and `Quot.sound`. The build target imports the audit as well as all proof modules.

| Theorems | Main modules under `lean_proofs/CertifiedAttention/` | Checked scope |
|---|---|---|
| 1 | `Potential` | Tilt derivative, normalization, disjoint partitions, participation and finite mass-separation implications |
| 2–3 | `Barrier`, `Geometry` | Same-transcript key/value adversaries; trace floor for a finite law with explicit matrix factors and SVD witnesses; attaining law in whitened principal coordinates |
| 4 | `Bennett`, `Sharp` | Population caps, zero variance, integral remainder, sharp finite-law log brackets, extremizers, width and explicit fourth-order error |
| 5–6 | `Barrier` | Rotation isometry, phasor bound, exact two-frequency Frobenius identity, gauge invariance and nuclear-to-Frobenius tail ratio |
| 7 | `Tilt`, `TiltCalculus` | Finite tilted law, convexity, ESS and KL including both variance integrals |
| 8–9 | `ValueEscape`, `Projected` | Normal equations, Gram order and simultaneous metric and spectral optimality; full-design certificate, exact gains over centring and no projection, Gram scan identity, curvature, equality and rank-one attainment, nonmonotone eviction example |
| 10 | `Normalization`, `Allocation` | Fréchet derivative, radial kernel and tangential bound, fractional exchange and quadratic threshold, simultaneous score/value perturbations |
| 11 | `Moments`, `Closure`, `Frontier` | Chi-square bounds, Cauchy–Schwarz and positive-remainder prices (21), (21a), exact and bracketed radius bounds, affine gap, two-sided masses, minimax weights and the mixed-frontier certificate |
| 12 | `Constants`, `NodeBounds`, `Rates`, `Pruning`, `Necessity`, `Grid`, `Symmetry`, `Crossover`, `FirstOrder` | Half-diameter spectral spread, bounded/Lipschitz rates, depth sufficiency, best-first cutoff and shell, conditional cap count, mixing and necessary mass, finite lattice variance, symmetry, half-mass and upper-resolution inequalities for both ball-based closure orders |
| Product corollary to 12 | `SinhRatio`, `ProductGrid` | Telescoping discrete-uniform MGF, calculus proof of the exact-variance proxy, product CGF (31a), exact masses and shares, mixed-moment estimator versus the dense mean, least dyadic depth, frontier size, zero-read threshold and overlap with 12(b.v) |

The product proof indexes rows by cube and position within the cube. `Grid.product_zero_read` compares the estimate using centre scores, value means and mixed summaries with the dense Gibbs mean. It assumes the same centred grid in every cube and a uniform row bound. Scaling both the value mean and the linear response by `exp(−κ)` removes the need for balanced values. `Grid.balanced_estimate` recovers the mixed term alone when the mean vanishes. Theorem 12(b.v) is for Algorithm 2 with the original ball-envelope price (21), not the alternative (21a).

The projector proofs use inverse witnesses: `X P X = X`, `X P` symmetric, and `H G H = H` for `H = Xᵀ X`. These Penrose identities suffice even when the design is singular. The proofs concern the mathematics, not a floating-point implementation. The Gaussian limit arguments, general low-rank approximation theorem, continuous cap distribution and end-to-end tree traversal complexity are not claimed as machine-checked.

## Numerical evidence (original workspace)

Both seeded CPU tests use NumPy and SciPy and exit nonzero on a counterexample. The runs below used Python 3.12, NumPy 2.5.5 and SciPy 1.18.1. Add `--quick` to either command for a short run that writes no results.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 verify_projected.py       # prints coverage and worst scaled discrepancies
python3 verify_thm12.py           # writes verify_thm12_results.json
```

**Theorems 5, 8 and 9.** `verify_projected.py` passed 357,155 checks of 25 relations. It used 1,152 synthetic segments (672 rank deficient, 192 wide) and 34,176 scan states, 29,568 partially cold. For each mask it compares an explicit orthogonal complement with two reconstructions from the updated moment and squared mass: the Gram pseudoinverse and a triangular solve on the independent columns of a pivoted QR. The largest absolute discrepancies in squared norm, divided by the original segment energy, were below `5.6e-14` and `1.1e-14` respectively on this run. It also tests the rotary identity, simultaneous optimality, both norm gains, equality cases and a three-row failure of monotone eviction.

**Theorems 11 and 12.** `verify_thm12.py` passed 453,708 checks of 76 relations. The fields `lattice`, `a_n_independence` and `b_scaling` give Table 3 (right), the fixed-scale depths and the fitted exponents. The empirical cap constant includes the count at the cut `n F = 1`. Table 3 uses the minimum measured chi over leaves, not its analytic lower bound. The separate `order_one` cases test the ball-envelope price in (21) in 8,430 node evaluations and run all three refinement rules on 210 lattice instances, including both threshold equalities in Theorem 12(b.v).

**Positive remainder and product masses.** The checks include 4,000 general nodes and 3,088 one-dimensional comparisons against direct sums, including one-point grids, zero and negative tilts, and non-dyadic sizes. The `product_grid` results compare 600 frontiers (15,696 cube evaluations) to dense attention, using balanced signs, centred vector values and arbitrary bounded vectors. The summary-only routine `close_product` uses the same log-sinh sum for the whole level. The least dyadic level certified 684 test cases, 48 at the threshold. A separate factorized check compares the two prices in dimensions 11–1,024 without materializing high-dimensional grids.

Other Section 6 sources, relative to the workspace root. Table 2 collects the language-model measurements of the first three items; its two columns are Qwen2.5-0.5B and Qwen3-0.6B.

- `results_theory_v2/dir1_results.json`: `exp1` gives the block medians (including `slack_med.best_cert`); `exp1_meta.post_var_ratio` gives within-block variance fractions. The five Theorem 3 rows of Table 2 are the minimum and maximum over the five partitions of `r_eff_q`, `geom_ell_lb_nats`, `slack_med.best_cert`, `leaf_sigma_med` and `bmax_std`, under the keys `qwen25` and `qwen3`. `exp2.rel` gives single-head closed-mode row fractions at 8,192 tokens under the five partitions. See `mode2/theory_v2/fmm_cert.py`.
- `docs/math_v2/dir2_spectral_residual.md`, Tables 2A and 2B: the reported group-gauge **median** certificate divided by RMS residual at half rank is 4.94 and 7.49 (shrunk query estimate on Qwen3). These are not ratios of two RMS quantities; Table 2 prints them next to `sqrt(D - r)` for scale only.
- `results_theory_v2/e2e_cpu_suite.json`, `exp1_closed_loop_s2ra`: select `mode=s2ra`, `key_bits=16`. The archived Qwen runs use the **uncentred** spectral test in Algorithm 1. The output projection `W_{O,h}` is applied when measuring each head error against its budget; there is no projection of the cold weights in these runs. Selected prefix rows are logical reads per query and KV group. KL is from dense to approximate predictions. In Table 2 the check counts are sums of `cert_checks` over the four runs and four tolerances of each model (344,064 + 458,752 = 802,816, `cert_violations` all zero), the error-to-budget entry is the maximum of `cert_max_ratio` over those runs, and the rows read, skipped shares and KL are `v_rows_read_mean`, `v_skip_pct` and `kl_mean` of the 8,192-token run at `eps_res` 0.05 and 0.10. See `mode2/theory_v2/run_e2e_cpu_suite.py` and `finish_e2e_cpu.py` in the same directory.
- The same JSON, `exp2a_phase_diagram` and `exp2b_cotrained_low_dint`: the greedy experiments use intersected envelopes, choose between sharpened order-zero and order-one estimates, and stop at `eta <= eps/(1+eps) * norm(O_hat)`. The scaled slack in Table 3 divides the median slack by `(64/8192)^(1/d)`. The matched-model work counts node evaluations plus rows read; see `mode2/theory_v2/run_exp2b_cotrained.py`.
