module

public import Mathlib

/-!
# Affine error on a centrally symmetric block

Pair opposite rows. Every affine fit has the same intercept on every pair. A secant
through the two median score levels attains the lower bound for that intercept.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Symmetric
open Real Finset

def slopeAt (m : ℝ) := if m = 0 then 1 else sinh m / m
def err (m x : ℝ) := exp x - (cosh m + slopeAt m * x)

/-- Secant residuals have a common sign on each reflected pair. -/
theorem secant_sign {m x : ℝ} (hm : 0 ≤ m) :
    (|x| ≤ m → err m x ≤ 0) ∧ (m ≤ |x| → 0 ≤ err m x) := by
  rcases hm.eq_or_lt with h | h
  · subst m
    simp only [err, cosh_zero, slopeAt, ite_true, one_mul]
    constructor
    · intro hx
      rw [abs_nonpos_iff.mp hx]
      simp
    · intro _
      linarith [add_one_le_exp x]
  have hc₁ : exp (-m) = cosh m + slopeAt m * (-m) := by
    rw [slopeAt, ite_eq_right h.ne', cosh_eq, sinh_eq]
    field_simp
    ring
  have hc₂ : exp m = cosh m + slopeAt m * m := by
    rw [slopeAt, ite_eq_right h.ne', cosh_eq, sinh_eq]
    field_simp
    ring
  have step (a b c : ℝ) (hab : a < b) (hbc : b < c) :
      (err m b - err m a) * (c-b) ≤ (err m c - err m b) * (b-a) := by
    have hh := convexOn_exp.slope_mono_adjacent (Set.mem_univ a) (Set.mem_univ c) hab hbc
    rw [div_le_div_iff₀ (sub_pos.mpr hab) (sub_pos.mpr hbc)] at hh
    unfold err
    linarith
  have hl : err m (-m) = 0 := sub_eq_zero.mpr hc₁
  have hu : err m m = 0 := sub_eq_zero.mpr hc₂
  have hm' : -m < m := by linarith
  rcases lt_trichotomy x (-m) with h₁ | h₁ | h₁
  · have hh := step x (-m) m h₁ hm'
    rw [hl, hu, sub_self, zero_mul, zero_sub] at hh
    have hp := nonpos_of_mul_nonpos_left hh (sub_pos.mpr hm')
    exact ⟨fun hx ↦ False.elim (not_le.mpr h₁ (abs_le.mp hx).1), fun _ ↦ neg_nonpos.mp hp⟩
  · subst x
    simp [hl]
  rcases lt_trichotomy x m with h₂ | h₂ | h₂
  · have hh := step (-m) x m h₁ h₂
    have hn : err m x ≤ 0 := by
      by_contra! hv
      rw [hl, hu, sub_zero, zero_sub] at hh
      exact (not_le.mpr ((mul_neg_of_neg_of_pos (neg_lt_zero.mpr hv) (sub_pos.mpr h₁)).trans
        (mul_pos hv (sub_pos.mpr h₂)))) hh
    exact ⟨fun _ ↦ hn, fun hx ↦ False.elim (not_le.mpr (abs_lt.mpr ⟨h₁,h₂⟩) hx)⟩
  · subst x
    simp [hu]
  · have hh := step (-m) m x hm' h₂
    rw [hl, hu, sub_self, zero_mul, sub_zero] at hh
    exact ⟨fun hx ↦ False.elim (not_le.mpr h₂ (abs_le.mp hx).2),
      fun _ ↦ nonneg_of_mul_nonneg_left hh (sub_pos.mpr hm')⟩

/-- Exact contribution of an opposite pair for the secant fit. -/
theorem pair_error {m : ℝ} (hm : 0 ≤ m) (x : ℝ) :
    |err m x| + |err m (-x)| = 2 * |cosh x - cosh m| := by
  have h : err m x + err m (-x) = 2 * (cosh x - cosh m) := by
    simp only [err, cosh_eq]
    ring
  rcases le_total |x| m with hx | hx
  · have hp := (secant_sign hm).1 hx
    have hn := (secant_sign (x := -x) hm).1 (by rwa [abs_neg])
    rw [abs_of_nonpos hp,abs_of_nonpos hn,abs_of_nonpos (by linarith : cosh x - cosh m ≤ 0)]
    linarith
  · have hp := (secant_sign hm).2 hx
    have hn := (secant_sign (x := -x) hm).2 (by rwa [abs_neg])
    rw [abs_of_nonneg hp,abs_of_nonneg hn,abs_of_nonneg (by linarith : 0 ≤ cosh x - cosh m)]
    linarith

/-- Every affine predictor has at least the intercept error on a reflected pair. -/
theorem pair_lower (x a b : ℝ) :
    2 * |cosh x - a| ≤ |exp x - (a + b)| + |exp (-x) - (a - b)| := by
  have h := abs_add_le (exp x - (a + b)) (exp (-x) - (a - b))
  rw [show exp x - (a + b) + (exp (-x) - (a - b)) = 2 * (cosh x - a) by
      rw [cosh_eq]; ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  exact h

/-- A balanced median witness realizes the least total absolute error among
all fits taking the values `a ± b i` on opposite members of pair `i`. -/
theorem optimal {I : Type*} [Fintype I] (x w b : I → ℝ) (a m : ℝ) (hm : 0 ≤ m)
    (hw : ∀ i, |w i| ≤ 1) (hzero : ∑ i, w i = 0)
    (hmed : ∀ i, w i * (cosh (x i) - cosh m) = |cosh (x i) - cosh m|) :
    ∑ i, (|err m (x i)| + |err m (-x i)|) ≤
    ∑ i, (|exp (x i) - (a + b i)| + |exp (-x i) - (a - b i)|) := by
  have hstep (i : I) :
      w i * (cosh (x i) - a) ≤ |cosh (x i) - a| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hw i)
  simp only [pair_error hm, ← hmed, mul_sub, sum_sub_distrib, ← sum_mul, hzero, zero_mul, mul_zero,
    sub_zero, ← mul_sum]
  have h := sum_le_sum (s := univ) fun i _ ↦ hstep i
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hzero, zero_mul, sub_zero] at h
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun i _ ↦ pair_lower (x i) a (b i)

end CertifiedAttention.Symmetric
