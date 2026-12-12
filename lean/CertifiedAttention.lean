module

public import CertifiedAttention.Potential
public import CertifiedAttention.Barrier
public import CertifiedAttention.ValueEscape
public import CertifiedAttention.Projected
public import CertifiedAttention.Frontier
public import CertifiedAttention.Crossover
public import CertifiedAttention.FirstOrder
public import CertifiedAttention.SinhRatio
public import CertifiedAttention.ProductGrid
public import CertifiedAttention.AxiomCheck

/-!
# The Geometry of Certified Softmax Attention

Public entry point for the finite Lean proofs. The modules follow the paper: Gibbs sums,
key-side barriers, value estimates and certified frontiers. `Crossover` includes the
deterministic tree and grid bounds. `AxiomCheck` lists every checked theorem. The accompanying
`BUILD.md` distinguishes these results from the unformalized limits and algorithmic arguments.
-/
