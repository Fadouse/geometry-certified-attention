module

public import Mathlib

/-!
# Theorem 1 · Eqs. (1)–(4)

The set `C` indexes rows, `s` gives scores, and `x` is a scalar value direction. The partition
`P` is a finite family of disjoint blocks. The phase statements here are deterministic
implications for finite mass shares, not Gaussian limit theorems.
-/

@[expose] public section
noncomputable section

namespace CertifiedAttention
open Finset Real
variable {ι : Type*} (s : ι → ℝ) (C : Finset ι)

def mass : ℝ := ∑ i ∈ C, exp (s i)

def prob (i : ι) : ℝ := exp (s i) / mass s C

def potential (x : ι → ℝ) (t : ℝ) : ℝ := log (mass (fun i ↦ s i + t * x i) C)

/-- Eq. (1). Every nonempty block has positive partition mass. -/
theorem mass_pos (h : C.Nonempty) : 0 < mass s C :=
  sum_pos (fun i _ ↦ exp_pos (s i)) h

/-- Eq. (1). Softmax weights are strictly positive. -/
theorem prob_pos (h : C.Nonempty) (i : ι) : 0 < prob s C i :=
  div_pos (exp_pos _) (mass_pos s C h)

/-- Eq. (1). The weights of a nonempty block sum to one. -/
theorem sum_prob (h : C.Nonempty) : ∑ i ∈ C, prob s C i = 1 := by
  unfold prob
  rw [← sum_div, show ∑ i ∈ C, exp (s i) = mass s C from rfl]
  exact div_self (mass_pos s C h).ne'

/-- Eq. (2). Exponentiating the untilted potential recovers the mass. -/
theorem potential_zero (x : ι → ℝ) (h : C.Nonempty) : exp (potential s C x 0) = mass s C := by
  simpa [potential] using exp_log (mass_pos s C h)

/-- Eq. (2). Differentiate in a value direction at any tilt, not just at zero. -/
theorem potential_deriv (x : ι → ℝ) (t : ℝ) (h : C.Nonempty) :
    HasDerivAt (potential s C x)
      (∑ i ∈ C, prob (fun j ↦ s j + t * x j) C i * x i) t := by
  have d : HasDerivAt (fun u : ℝ ↦ ∑ i ∈ C, exp (s i + u * x i))
      (∑ i ∈ C, exp (s i + t * x i) * x i) t := by
    apply HasDerivAt.fun_sum
    intro i _
    simpa using (((hasDerivAt_id' t).mul_const (x i)).const_add (s i)).exp
  have dn := d.log (mass_pos (fun i ↦ s i + t * x i) C h).ne'
  unfold potential prob mass
  simpa only [sum_div, div_mul_eq_mul_div] using dn

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def mean (v : ι → E) : E := ∑ i ∈ C, prob s C i • v i

/-- Eqs. (2)–(3). The weighted mean is the numerator divided by the partition mass. -/
theorem mean_as_ratio (v : ι → E) :
    mean s C v = (mass s C)⁻¹ • ∑ i ∈ C, exp (s i) • v i := by
  simp only [mean, prob, div_eq_inv_mul, smul_sum, mul_smul]

section Partition
variable [DecidableEq ι] (P : Finset (Finset ι))
  (hd : (P : Set (Finset ι)).PairwiseDisjoint id)
include hd in
/-- Eq. (3). Disjoint union adds masses. -/
theorem partition_mass : mass s (P.biUnion id) = ∑ B ∈ P, mass s B :=
  sum_biUnion hd

include hd in
/-- Eq. (3). Block shares form a probability vector. -/
theorem partition_weights (h : (P.biUnion id).Nonempty) :
    ∑ B ∈ P, mass s B / mass s (P.biUnion id) = 1 := by
  rw [← sum_div, ← partition_mass s P hd, div_self (mass_pos s _ h).ne']

include hd in
/-- Eq. (3). Recover the global output by mixing conditional means. -/
theorem partition_mean (h : ∀ B ∈ P, B.Nonempty) (v : ι → E) :
    mean s (P.biUnion id) v = ∑ B ∈ P, (mass s B / mass s (P.biUnion id)) • mean s B v := by
  rw [mean, sum_biUnion hd]
  apply sum_congr rfl
  intro B hB
  rw [mean, smul_sum]
  apply sum_congr rfl
  intro i _
  rw [smul_smul]
  congr 1
  unfold prob
  have hpos := (mass_pos s B (h B hB)).ne'
  simp only [div_eq_mul_inv]
  field_simp
end Partition

/-! Theorem 1: the identities and finite-size implications used in the phase argument. -/

def participation : ℝ := (∑ i ∈ C, prob s C i ^ 2)⁻¹

/-- Theorem 1(iv). Participation is the squared mass at temperature one divided by the mass at
doubled scores. -/
theorem participation_identity :
    participation s C = mass s C ^ 2 / mass (fun i ↦ 2 * s i) C := by
  unfold participation prob
  simp only [div_pow, ← sum_div, inv_div, mass]
  simp only [two_mul, exp_add, sq]

/-- Theorem 1(ii), (iv). Cauchy–Schwarz bounds mass on a set of given size by its squared mass. -/
theorem share_sq_le (p : ι → ℝ) : (∑ i ∈ C, p i) ^ 2 ≤ C.card * ∑ i ∈ C, p i ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq C (fun _ ↦ (1 : ℝ)) p

/-- Theorem 1(iv). The finite participation ratio never exceeds the number of rows. -/
theorem participation_le_card (h : C.Nonempty) : participation s C ≤ C.card := by
  have hp := sum_pos (s := C) (fun i _ ↦ pow_pos (prob_pos s C h i) 2) h
  rw [participation, inv_le_iff_one_le_mul₀ hp]
  simpa [sum_prob s C h] using share_sq_le C (prob s C)

/-- Theorems 1(ii–iv), 9(iii). If the top set carries little ordinary mass and almost all squared
mass, its complement simultaneously retains ℓ¹ and loses ℓ². -/
theorem mass_separation [DecidableEq ι] (T : Finset ι) (hT : T ⊆ C) (h : C.Nonempty)
    {δ ρ : ℝ} (hr : 0 ≤ ρ)
    (h₁ : ∑ i ∈ T, prob s C i ≤ δ)
    (h₂ : (1 - ρ ^ 2) * ∑ i ∈ C, prob s C i ^ 2 ≤ ∑ i ∈ T, prob s C i ^ 2) :
    (1 - δ ≤ ∑ i ∈ C \ T, prob s C i) ∧
    √(∑ i ∈ C \ T, prob s C i ^ 2) ≤ ρ * √(∑ i ∈ C, prob s C i ^ 2) := by
  constructor
  · rw [sum_sdiff_eq_sub hT, sum_prob s C h]
    exact sub_le_sub_left h₁ _
  · rw [sum_sdiff_eq_sub hT, ← sqrt_sq hr, ← sqrt_mul (sq_nonneg ρ)]
    apply sqrt_le_sqrt
    linarith

end CertifiedAttention
