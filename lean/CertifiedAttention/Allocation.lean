module

public import CertifiedAttention.Potential

/-!
# Theorem 10(ii–iii) · Eqs. (16)–(17)

In the fractional comparison, `r` and `s` are fractions read and `e` is the error paid for a
fully cold row. In `Joint`, `p` is the approximate softmax, `δ` the score correction, and `v`
and `w` the true and predicted values.
-/

@[expose] public section
noncomputable section
namespace CertifiedAttention
open Finset Real
variable {ι H : Type*} [Fintype ι] [Fintype H]

/-- Theorem 10(ii). Exchange certificate: a threshold solution is cheapest among fractional
solutions leaving no larger cold cost. The level may carry ties. -/
theorem fractional_optimal (e r s : ι → ℝ) {τ : ℝ} (ht : 0 < τ)
    (hs : ∀ i, s i ∈ Set.Icc (0 : ℝ) 1)
    (hhi : ∀ i, τ < e i → r i = 1) (hlo : ∀ i, e i < τ → r i = 0)
    (hbudget : ∑ i, e i * (1 - s i) ≤ ∑ i, e i * (1 - r i)) :
    ∑ i, r i ≤ ∑ i, s i := by
  have h (i : ι) : τ * r i - τ * s i ≤ e i * (1 - s i) - e i * (1 - r i) := by
    rcases lt_trichotomy τ (e i) with hi | hi | hi
    · rw [hhi i hi]; nlinarith [(hs i).2]
    · rw [hi]; linarith
    · rw [hlo i hi]; nlinarith [(hs i).1]
  have he := sum_le_sum (s := univ) (fun i _ ↦ h i)
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum] at he
  exact le_of_mul_le_mul_left (by linarith) ht

/-- Theorem 10(ii). The threshold used in the quadratic model. The probabilities may omit some mass
(e.g. a suffix that is always read exactly). -/
theorem threshold (α : H → ℝ) (p : H → ι → ℝ) (C : Finset ι) {τ : ℝ} (ht : 0 ≤ τ)
    (ha : ∀ h, 0 ≤ α h) (hp : ∀ h j, 0 ≤ p h j) (htot : ∀ h, ∑ j, p h j ≤ 1)
    (hc : ∀ j ∈ C, √(∑ h, (α h * p h j) ^ 2) ≤ τ) :
    ∑ j ∈ C, (∑ h, (α h * p h j) ^ 2) / 2 ≤ (τ / 2) * ∑ h, α h := by
  have hj (j : ι) (hj : j ∈ C) (h : H) : (α h * p h j) ^ 2 ≤ τ * (α h * p h j) := by
    have h0 := mul_nonneg (ha h) (hp h j)
    have h1 := single_le_sum (s := univ) (fun k _ ↦ sq_nonneg (α k * p k j)) (mem_univ h)
    have h2 := (sqrt_le_sqrt h1).trans (hc j hj)
    rw [sqrt_sq h0] at h2
    rw [sq]; exact mul_le_mul_of_nonneg_right h2 h0
  rw [← sum_div, sum_comm, div_mul_eq_mul_div, mul_sum]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sum_le_sum
  intro h _
  calc
    _ ≤ ∑ j ∈ C, τ * (α h * p h j) := sum_le_sum (fun j hmem ↦ hj j hmem h)
    _ = τ * α h * ∑ j ∈ C, p h j := by rw [← mul_sum, ← mul_sum, mul_assoc]
    _ ≤ τ * α h := mul_le_of_le_one_right (mul_nonneg ht (ha h))
      ((sum_le_sum_of_subset_of_nonneg (subset_univ C) (fun i _ _ ↦ hp h i)).trans (htot h))

/-- Theorem 10(ii). The paper's sufficient level, when at least one head has positive sensitivity. -/
theorem threshold_budget (sensitivity budget coldCost : ℝ) (ha : 0 < sensitivity)
    (he : coldCost ≤ (2 * budget / sensitivity / 2) * sensitivity) : coldCost ≤ budget := by
  refine he.trans_eq ?_
  field_simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def bary (w : ι → ℝ) (v : ι → E) := (∑ i, w i)⁻¹ • ∑ i, w i • v i

/-- Theorem 10(iii), Eq. (16). Deviations from a normalized weighted mean sum to zero. -/
theorem bary_balance (w : ι → ℝ) (v : ι → E) (hw : (∑ i, w i) ≠ 0) :
    ∑ i, w i • (bary w v - v i) = 0 := by
  simp only [smul_sub, sum_sub_distrib, ← sum_smul, bary, smul_inv_smul₀ hw, sub_self]

namespace Joint
variable (p δ : ι → ℝ) (v w : ι → E)

def shifted (i : ι) := p i * exp (δ i)
def X := ∑ i, p i * max (exp (δ i) - 1) 0
def Y := ∑ i, p i * max (1 - exp (δ i)) 0

/-- Theorem 10(iii), Eq. (17). Positive and negative score changes determine the new normalizer. -/
theorem normalizer (ht : ∑ i, p i = 1) :
    ∑ i, shifted p δ i = 1 + X p δ - Y p δ := by
  have hh (i : ι) : shifted p δ i = p i + p i * max (exp (δ i) - 1) 0 -
      p i * max (1 - exp (δ i)) 0 := by
    unfold shifted
    rcases le_total 1 (exp (δ i)) with h | h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  simp only [hh, sum_sub_distrib, sum_add_distrib, ht, X, Y]

/-- Theorem 10(iii), Eq. (17). Their sum is the absolute change in unnormalized weights. -/
theorem absolute_change (hp : ∀ i, 0 ≤ p i) :
    ∑ i, |shifted p δ i - p i| = X p δ + Y p δ := by
  rw [X, Y, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [shifted, ← mul_sub_one, abs_mul, abs_of_nonneg (hp i)]
  rcases le_total 1 (exp (δ i)) with h | h
  · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]; ring

/-- Theorem 10(iii), Eq. (16). Softmax at shifted scores is the normalized tilt of the old weights. -/
theorem softmax_shift (s : ι → ℝ) [Nonempty ι] :
    mean (fun i ↦ s i + δ i) univ v = bary (shifted (prob s univ) δ) v := by
  have h := mass_pos s univ univ_nonempty
  have hshift (i : ι) : shifted (prob s univ) δ i = exp (s i + δ i) / mass s univ := by
    rw [shifted, prob, exp_add, div_mul_eq_mul_div]
  rw [mean_as_ratio, bary]
  simp only [hshift, ← sum_div, inv_div]
  simp only [div_eq_inv_mul, mul_smul, ← smul_sum, mass]
  unfold mass at h
  rw [smul_inv_smul₀ h.ne']

/-- Theorem 10(iii), Eq. (16). Split the error into score and value terms before dividing by the
normalizer. -/
theorem decomposition (ht : ∑ i, p i = 1) (hl : (∑ i, shifted p δ i) ≠ 0) :
    (∑ i, shifted p δ i) • (bary (shifted p δ) v - bary p w) =
      (∑ i, (shifted p δ i - p i) • (w i - bary p w)) +
      ∑ i, shifted p δ i • (v i - w i) := by
  have hb := bary_balance p w (ht.trans_ne one_ne_zero)
  have hb' : (∑ i, shifted p δ i) • bary (shifted p δ) v = ∑ i, shifted p δ i • v i :=
    smul_inv_smul₀ hl _
  rw [smul_sub, hb', sum_smul, ← sum_sub_distrib, ← sum_add_distrib]
  conv_lhs => rw [← add_zero (∑ i, _), ← hb, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  module

/-- Theorem 10(iii), Eq. (17). `A` only has to control rows with a nonzero score error. -/
theorem triangle [Nonempty ι] (Δ : ι → ℝ) {A : ℝ}
    (hp : ∀ i, 0 < p i) (ht : ∑ i, p i = 1)
    (hd : ∀ i, δ i ≤ Δ i) (ha : ∀ i, δ i ≠ 0 → ‖w i - bary p w‖ ≤ A) :
    ‖bary (shifted p δ) v - bary p w‖ ≤
      (X p δ + Y p δ) / (1 + X p δ - Y p δ) * A +
      (1 / (1 - Y p δ)) * ∑ i, p i * exp (Δ i) * ‖v i - w i‖ := by
  have hy : Y p δ < 1 := by
    apply lt_of_lt_of_eq _ ht
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro i _
    exact mul_lt_of_lt_one_right (hp i) (max_lt (by linarith [exp_pos (δ i)]) zero_lt_one)
  have hx : 0 ≤ X p δ := sum_nonneg (fun i _ ↦ mul_nonneg (hp i).le (le_max_right _ _))
  have hl : 0 < ∑ i, shifted p δ i := by rw [normalizer p δ ht]; linarith
  have h1 : ‖∑ i, (shifted p δ i - p i) • (w i - bary p w)‖ ≤ (X p δ + Y p δ) * A := by
    rw [← absolute_change p δ (fun i ↦ (hp i).le), sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum ?_)
    intro i _
    rw [norm_smul, norm_eq_abs]
    by_cases hi : δ i = 0
    · simp [shifted, hi]
    · exact mul_le_mul_of_nonneg_left (ha i hi) (abs_nonneg _)
  have h2 : ‖∑ i, shifted p δ i • (v i - w i)‖ ≤ ∑ i, p i * exp (Δ i) * ‖v i - w i‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum ?_)
    intro i _
    rw [shifted, norm_smul_of_nonneg (mul_pos (hp i) (exp_pos _)).le]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hd i)) (hp i).le) (norm_nonneg _)
  have h := norm_add_le_of_le h1 h2
  rw [← decomposition p δ v w ht hl.ne', norm_smul_of_nonneg hl.le,
    normalizer p δ ht] at h
  rw [normalizer p δ ht] at hl
  apply le_of_mul_le_mul_left _ hl
  refine h.trans ?_
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hl.ne', ← mul_assoc, mul_one_div]
  exact add_le_add_right (le_mul_of_one_le_left ((norm_nonneg _).trans h2) (by rw [le_div_iff₀ (by linarith)]; linarith)) _

end Joint
end CertifiedAttention
