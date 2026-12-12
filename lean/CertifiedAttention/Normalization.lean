module

public import CertifiedAttention.Potential

/-!
# Theorem 10(i) · Eq. (15)

The real Hilbert-space calculation uses width `d`, regularizer `ε`, input `y` and perturbation
`z`. The gain `G` may be any continuous linear map; the last bound specializes it to
coordinate gains.
-/

@[expose] public section
noncomputable section
namespace CertifiedAttention.RMS
open Real
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def scale (d ε : ℝ) (y : E) : ℝ := √(‖y‖ ^ 2 / d + ε)

def normalize (G : E →L[ℝ] E) (d ε : ℝ) (y : E) : E := (scale d ε y)⁻¹ • G y

def radial (y z : E) : E := (⟪y, z⟫ / ‖y‖ ^ 2) • y

def tangent (y z : E) : E := z - radial y z

/-- Theorem 10(i), Eq. (15). The tangential component is orthogonal to the input. -/
theorem tangent_perp (y z : E) : ⟪y, tangent y z⟫ = 0 := by
  by_cases hy : y = 0
  · simp [hy]
  have h : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  rw [tangent, inner_sub_right, radial, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp; ring

variable (G : E →L[ℝ] E) {d ε : ℝ} (y z : E)

/-- Theorem 10(i), Eq. (15). The Fréchet derivative in rank-one form, including the origin when ε >
0. -/
theorem jacobian (h : 0 < ‖y‖ ^ 2 / d + ε) :
    DifferentiableAt ℝ (normalize G d ε) y ∧
    fderiv ℝ (normalize G d ε) y z = (scale d ε y)⁻¹ • G z -
      (⟪y, z⟫ / (d * scale d ε y ^ 3)) • G y := by
  have h0 := (((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_smul d⁻¹).add_const ε)
  have hd : HasFDerivAt (fun x : E ↦ ‖x‖ ^ 2 / d + ε)
      (d⁻¹ • (2 • innerSL ℝ y)) y := by
    simpa [Pi.smul_def, smul_eq_mul, div_eq_inv_mul] using h0
  have hs := hd.sqrt h.ne'
  have hi := (hasDerivAt_inv (Real.sqrt_pos.2 h).ne').comp_hasFDerivAt y hs
  have hn := hi.smul G.hasFDerivAt
  refine ⟨hn.differentiableAt, ?_⟩
  unfold normalize scale
  erw [hn.fderiv]
  simp [smul_eq_mul, two_smul, sub_eq_add_neg, ← neg_smul]
  congr 2
  ring

/-- Theorem 10(i), Eq. (15). Separate the tangential and regularized radial terms. -/
theorem projected_jacobian (hd : 0 < d) (he : 0 ≤ ε) (hy : y ≠ 0) :
    fderiv ℝ (normalize G d ε) y z = (scale d ε y)⁻¹ •
      G (tangent y z + (ε / scale d ε y ^ 2) • radial y z) := by
  have h : 0 < ‖y‖ ^ 2 / d + ε := by positivity
  have hs : scale d ε y ^ 2 = ‖y‖ ^ 2 / d + ε := sq_sqrt h.le
  have hp : 0 < scale d ε y := sqrt_pos.mpr h
  have hny := norm_pos_iff.mpr hy
  have heq : (scale d ε y)⁻¹ * ((ε / scale d ε y ^ 2 - 1) * (⟪y, z⟫ / ‖y‖ ^ 2)) =
      -(⟪y, z⟫ / (d * scale d ε y ^ 3)) := by
    field_simp
    field_simp at hs
    linear_combination -⟪y, z⟫ * hs
  rw [(jacobian G y z h).2, tangent, radial, map_add, map_sub]
  simp only [map_smul]
  rw [sub_eq_add_neg, ← neg_smul, ← heq]
  module

/-- Theorem 10(i), Eq. (15). With zero regularization the input direction lies in the kernel. -/
theorem radial_annihilation (hd : 0 < d) (hy : y ≠ 0) :
    fderiv ℝ (normalize G d 0) y y = 0 := by
  rw [projected_jacobian G y y hd le_rfl hy]
  simp [tangent, radial, hy]

/-- Theorem 10(i), Eq. (15). Only the tangential perturbation enters the zero-regularizer bound. -/
theorem tangent_bound (hd : 0 < d) (hy : y ≠ 0) :
    ‖fderiv ℝ (normalize G d 0) y z‖ ≤ ‖G‖ * √d * ‖tangent y z‖ / ‖y‖ := by
  rw [projected_jacobian G y z hd le_rfl hy, zero_div, zero_smul, add_zero,
    norm_smul, norm_inv, Real.norm_eq_abs, scale, abs_of_nonneg (sqrt_nonneg _),
    add_zero, sqrt_div (sq_nonneg _), sqrt_sq (norm_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (G.le_opNorm _) (by positivity)).trans_eq ?_
  rw [inv_div]; ring

/-- Theorem 10(i), Eq. (15). For diagonal gains the operator norm is bounded by any coordinate sup
bound. -/
theorem gain_bound {D : Type*} [Fintype D]
    (A : EuclideanSpace ℝ D →L[ℝ] EuclideanSpace ℝ D) (g : D → ℝ) {M : ℝ}
    (hm : 0 ≤ M) (hg : ∀ i, |g i| ≤ M) (ha : ∀ x i, (A x) i = g i * x i) : ‖A‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound _ hm
  intro x
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← sqrt_sq hm,
    ← sqrt_mul (sq_nonneg M), Finset.mul_sum]
  apply sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  rw [ha, norm_mul, Real.norm_eq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hg i) 2) (sq_nonneg _)

end CertifiedAttention.RMS
