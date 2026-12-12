# The Geometry of Certified Softmax Attention

[![DOI](https://zenodo.org/badge/github/1493619524.svg)](https://doi.org/10.5281/zenodo.25115417)

**Gibbs Phase Transitions, Nuclear-Norm Lower Bounds, and the Frozen-$L_2$ Escape**

*YanXin Li*

This repository contains the complete, self-contained artifacts accompanying the paper **The Geometry of Certified Softmax Attention**:

1. **Paper (`paper/`)** — Full 26-page LaTeX monograph, ten print-size vector figures (`fig0` dichotomy map + `fig1`–`fig9` visual proofs), BibTeX bibliography, deterministic build script, and precompiled PDF.
2. **Lean 4 Formalization (`lean/`)** — 298 machine-checked theorem and lemma declarations across 25 modular proof files plus a standalone axiom audit (`CertifiedAttention/AxiomCheck.lean`), verified with **zero `sorry`**, **zero custom axioms**, and **only standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
3. **CPU Verification & Figure Code (`verification/`, `results/`)** — Standalone NumPy/SciPy stress test covering **810,863 checks of 101 relations across Theorems 5, 8, 9, 11, and 12 (`verify_projected.py` + `verify_thm12.py`) with zero counterexamples**, figure regeneration script, and closed-loop certified attention verification scripts (`0` GPU required).

---

## Repository Layout

```text
geometry-certified-attention/
├── paper/
│   ├── geometry_certified_attention.tex   # Full LaTeX manuscript
│   ├── geometry_certified_attention.pdf   # Deterministically compiled PDF (26 pages)
│   ├── references.bib                     # Bibliography
│   ├── build.sh                           # Deterministic offline LaTeX build
│   ├── BUILD.md                           # Detailed provenance & build notes
│   └── figures/                           # 10 print-size vector figures (fig0..fig9)
├── lean/
│   ├── lean-toolchain                     # leanprover/lean4:v4.37.0-rc2
│   ├── lakefile.toml                      # Lake configuration
│   ├── lake-manifest.json                 # Pinned Mathlib4 manifest
│   ├── CertifiedAttention.lean            # Root entry point
│   └── CertifiedAttention/                # 25 proof modules + AxiomCheck.lean (298 theorems)
├── verification/
│   ├── requirements.txt                   # Python dependencies
│   ├── verify_projected.py                # Theorems 5(iii), 8, 9 projected-certificate stress test (357,155 checks)
│   ├── verify_thm12.py                    # Theorem 12(a)&(b) CPU stress test (453,708 checks)
│   ├── make_math_figures.py               # Regenerates all 10 vector figures + overlap checks
│   ├── fmm_cert.py                        # Certified Log-Semiring FMM & Bennett bracket
│   ├── run_e2e_cpu_suite.py               # Closed-loop S2RA & Schatten-1 phase diagram suite
│   ├── finish_e2e_cpu.py                  # 8K PG-19 closed-loop S2RA evaluation
│   └── run_exp2b_cotrained.py             # Co-trained low-d_int Transformer benchmark
├── results/
│   ├── verify_thm12_results.json          # Full 453,708-check Theorem 12 output
│   ├── e2e_cpu_suite.json                 # Closed-loop LLM & phase-diagram metrics
│   └── dir1_results.json                  # Block-envelope measurements on frozen LLMs
├── verify_all.sh                          # One-command verification runner
├── LICENSE                                # MIT (code & Lean); CC-BY 4.0 (manuscript)
└── .gitignore
```

---

## Main Results & Lean 4 Coverage

Every proof module under `lean/CertifiedAttention/` is self-contained and documented with exact cross-references to the paper's theorems, lemmas, and equations.

| Paper Result | Summary | Lean 4 Modules | Machine-Checked Scope |
|---|---|---|---|
| **Theorem 1** | Double Gibbs phase transition (mass vs. squared-mass freezing) | `Potential` | Tilted log-potential, derivative, softmax normalization, partition identities, participation ratio, and finite mass-separation implications |
| **Theorem 2** | Raw-cache minimax lower bound | `Barrier` | Balanced same-transcript key and value adversaries |
| **Theorem 3** | Schatten-1 (nuclear-norm) ellipsoid floor & attainment | `Geometry` | Quadratic containment, matrix trace CS, finite-law Schatten-1 floor with factor/SVD witnesses, and principal-axis attainment |
| **Theorem 4** | Sharp two-point Bennett–Chebyshev CGF bracket & cubic width | `Bennett`, `Sharp` | Samuelson & Bhatia–Davis variance caps, zero-variance case, integral Hermite remainder, two-atom extremal laws, log/sinh widths, and explicit $O(\Delta^4)$ cubic expansion |
| **Theorem 5** | Rotary position embedding (RoPE) dephasing | `Barrier` | 2D rotation isometry and nonresonant complex Dirichlet phasor bound |
| **Theorem 6** | Gauge-optimal low-rank truncation & nuclear tail trap | `Barrier` | $GL(D)$ inverse-gauge score identity and nuclear-vs-Frobenius tail ratio |
| **Theorem 7** | Query-tilt Kish ESS collapse & KL convexity | `Tilt`, `TiltCalculus` | Tilted law, CGF convexity, exact ESS/KL identities, nonnegativity, and integrated variance formulas |
| **Theorem 8** | Loewner & simultaneous metric/spectral optimality of unweighted OLS | `ValueEscape` | Normal equations from projector identities, Loewner minimality $R^\top R \preceq R'^\top R'$, simultaneous trace & spectral-norm optimality for every head |
| **Theorem 9** | Projected spectral-$\ell_2$ value certificate ($I - P_{X_c}$) | `ValueEscape` | Full design-matrix orthogonality $R_c^\top P_{X_c}=0$, nested norm chain, singular-design Gram identity, rank-one sharpness, and 3-row nonmonotone eviction counterexample |
| **Theorem 10** | Pre-Norm RMSNorm Jacobian, KKT allocation & joint score–value bound | `Normalization`, `Allocation` | Exact Fréchet derivative, radial annihilation ($\epsilon = 0$), tangential norm bound, fractional exchange & quadratic threshold, normalized joint perturbation bound |
| **Theorem 11** | Certified multipole frontier error bound & radius price Eq. (21a) | `Moments`, `Closure`, `Frontier` | $\chi^2$ bounds, order-0/1 closures, exact & bracketed $\ell_1\text{--}\ell_\infty$ radius prices, two-sided mass brackets, minimax weight safety, and mixed-frontier inequality |
| **Theorem 12 & Corollary** | Closure rates ($p\in\{1,2,3\}$), pruning, lattice crossovers & product-mass order-1 closure without $\sqrt{d}$ | `Constants`, `NodeBounds`, `Rates`, `Pruning`, `Necessity`, `Grid`, `Symmetry`, `Crossover`, `SinhRatio`, `ProductGrid` | Sharp half-diameter spread, bounded/Lipschitz rates, depth sufficiency, best-first cutoff & shell, conditional cap count, mixing/necessary mass, finite lattice variance & reflection, order-0/order-1 ball crossovers (b.iv–b.v), exact 1D log-sinh sub-Gaussianity ($u^2/6$), zero-read threshold $b(\beta\sqrt{M_V/(6\varepsilon)})^d$, and $d\ge 11$ separation |

**Scope honesty:** The Lean 4 development verifies the mathematical identities and finite deterministic bounds listed above. Gaussian random-energy asymptotics, the general low-rank spectral approximation theorem, the continuous cap distribution, and full end-to-end algorithmic traversal complexity are proved in the paper and numerically stress-tested in Python, and are not claimed as mechanized in Lean.

---

## Quickstart

### 1. Build the Paper (Offline, Deterministic)

Requires TeX Live (`pdflatex`, `bibtex`, `microtype`, `algorithm`, `algpseudocode`, Latin Modern, AMS packages).

```bash
cd paper
./build.sh
```

This compiles `geometry_certified_attention.pdf` deterministically without network access or a prebuilt `.bbl`.

### 2. Verify All 298 Lean 4 Theorems

Requires [Elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.37.0-rc2` from `lean/lean-toolchain`).

```bash
cd lean
lake exe cache get                      # fetch prebuilt Mathlib4 oleans (first run only)
lake build CertifiedAttention
lake env lean CertifiedAttention/AxiomCheck.lean
```

`AxiomCheck.lean` prints the exact axiom set for all 298 named theorems and confirms every theorem depends exclusively on `[propext, Classical.choice, Quot.sound]` with zero `sorry`.

### 3. Run the Python Verification & Figure Suite (CPU Only)

```bash
pip install -r verification/requirements.txt

# Quick sanity stress tests (~15 seconds total, 0 failures)
python3 verification/verify_projected.py --quick
python3 verification/verify_thm12.py --quick

# Full CPU stress tests (357,155 + 453,708 = 810,863 checks, 0 failures)
python3 verification/verify_projected.py
python3 verification/verify_thm12.py

# Regenerate all 10 print-size vector figures (requires matplotlib + TeX + pdftoppm)
python3 verification/make_math_figures.py
```

Or run the one-command verifier from the repository root:

```bash
./verify_all.sh
```

---

## Citation

```bibtex
@misc{li2026geometry_certified_attention,
  title  = {The Geometry of Certified Softmax Attention: Gibbs Phase Transitions, Nuclear-Norm Lower Bounds, and the Frozen-$L_2$ Escape},
  author = {YanXin Li},
  year   = {2026}
}
```

## License

- Source code (`verification/`, `lean/`, build scripts): **MIT License** (see `LICENSE`).
- Manuscript and vector figures (`paper/`): **CC-BY 4.0**.
