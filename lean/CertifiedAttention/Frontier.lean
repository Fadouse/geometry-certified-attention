module

public import Mathlib

/-!
# Normalizing a frontier by its upper mass

All vectors lie in an arbitrary real normed space. The first result works directly on
rows, with centre weights `a` and local score deviations `x`. For the centred result
the arguments are aggregated over nodes and include the centre weights.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Frontier
open Finset Real

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bound the first-order residual by its total nonnegative mass. -/
theorem positive_remainder (a x : I → ℝ) (v : I → E) {M : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hc : ∑ i, a i * x i = 0) (hv : ∀ i, ‖v i‖ ≤ M) :
    ‖(∑ i, (a i * exp (x i)) • v i) - ∑ i, (a i * (1 + x i)) • v i‖ ≤
    ((∑ i, a i * exp (x i)) - ∑ i, a i) * M := by
  have hw (i : I) : a i * (1 + x i) ≤ a i * exp (x i) :=
    mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (x i)]) (ha i)
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, (a i * exp (x i) - a i * (1 + x i)) * M := by
      refine sum_le_sum fun i _ ↦ ?_
      rw [← sub_smul, norm_smul_of_nonneg (sub_nonneg.mpr (hw i))]
      exact mul_le_mul_of_nonneg_left (hv i) (sub_nonneg.mpr (hw i))
    _ = _ := by simp only [← sum_mul, sum_sub_distrib, mul_add, mul_one, sum_add_distrib, hc, add_zero]

/-- The first-order frontier certificate, normalized once for all rows. -/
theorem first_order (a x : I → ℝ) (v : I → E) (O : E) {M U : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hc : ∑ i, a i * x i = 0) (hv : ∀ i, ‖v i‖ ≤ M)
    (hO : ‖O‖ ≤ M) (hu : 0 < U) (hb : ∑ i, a i * exp (x i) ≤ U)
    (hz : (∑ i, a i * exp (x i)) • O = ∑ i, (a i * exp (x i)) • v i) :
    ‖O - U⁻¹ • ∑ i, (a i * (1 + x i)) • v i‖ ≤ M * (1 - (∑ i, a i) / U) := by
  let Z := ∑ i, a i * exp (x i)
  let B := ∑ i, (a i * (1 + x i)) • v i
  change ‖O - U⁻¹ • B‖ ≤ _
  apply le_of_mul_le_mul_left _ hu
  rw [← norm_smul_of_nonneg hu.le, smul_sub, smul_inv_smul₀ hu.ne',
      show U • O - B = (U - Z) • O + (Z • O - B) by module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul_of_nonneg (show 0 ≤ U - Z from sub_nonneg.mpr hb),
      show Z • O = _ from hz]
  refine (add_le_add (mul_le_mul_of_nonneg_left hO (sub_nonneg.mpr hb))
    (positive_remainder a x v ha hc hv)).trans_eq ?_
  field_simp
  ring

/-- Sum of centred local errors with true masses `z` bracketed by `l` and `u`.
`r i` includes the local value radius, Taylor remainder and centre weight. -/
theorem centred (z l u r : I → ℝ) (n nh b : I → E) (O : E) {M : ℝ}
    (hu : 0 < ∑ i, u i) (hz : (∑ i, z i) • O = ∑ i, n i)
    (hl : ∀ i, l i ≤ z i) (hh : ∀ i, z i ≤ u i)
    (hm : ∀ i, ‖O - b i‖ ≤ 2 * M)
    (hr : ∀ i, ‖n i - nh i + (u i - z i) • b i‖ ≤ r i) :
    ‖O - (∑ i, u i)⁻¹ • ∑ i, nh i‖ ≤
      (∑ i, (2 * M * (u i - l i) + r i)) / ∑ i, u i := by
  rw [le_div_iff₀ hu, mul_comm, ← norm_smul_of_nonneg hu.le, smul_sub, smul_inv_smul₀ hu.ne']
  have hsplit : (∑ i, u i) • O - ∑ i, nh i =
      ∑ i, ((u i - z i) • O + (n i - nh i)) := by
    rw [sum_add_distrib, ← sum_smul, sum_sub_distrib, sum_sub_distrib, sub_smul, hz]
    abel
  rw [hsplit]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
  have h := sub_nonneg.mpr (hh i)
  rw [show (u i - z i) • O + (n i - nh i) =
      (u i - z i) • (O - b i) + (n i - nh i + (u i - z i) • b i) by module]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hr i))
  rw [norm_smul_of_nonneg h, mul_comm (2 * M)]
  exact mul_le_mul (sub_le_sub_left (hl i) _) (hm i) (norm_nonneg _) (h.trans (sub_le_sub_left (hl i) _))

end CertifiedAttention.Frontier
