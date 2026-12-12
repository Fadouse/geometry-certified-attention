module

public import CertifiedAttention.Tilt

/-!
# Theorem 7 · Eq. (12)

The second derivative of the finite log moment generating function is the tilted variance.
Integrating that variance gives the two exact information identities.
-/

@[expose] public section
noncomputable section
namespace CertifiedAttention.Tilt
open Finset Real intervalIntegral
variable {ι : Type*} [Fintype ι] (a x : ι → ℝ)

def variance (t : ℝ) := ∑ i, tilt a x t i * (x i - deriv (K a x) t) ^ 2

variable [Nonempty ι] (ha : ∀ i, 0 < a i)
include ha

/-- Theorem 7, Eq. (12). Use the actual derivative as the CGF slope in the chain rule. -/
theorem has_derivative (t : ℝ) : HasDerivAt (K a x) (deriv (K a x) t) t :=
  (derivative a x ha t).differentiableAt.hasDerivAt

/-- Theorem 7, Eq. (12). Differentiate a single tilted probability. -/
theorem tilt_derivative (t : ℝ) (i : ι) :
    HasDerivAt (fun u ↦ tilt a x u i) (tilt a x t i * (x i - deriv (K a x) t)) t := by
  have he (u : ℝ) : tilt a x u i = a i * exp (u * x i - K a x u) := by
    rw [K, exp_sub, exp_log (mgf_pos a x ha u), tilt, mul_div_assoc]
  simp only [he]
  simpa only [one_mul, mul_assoc, Pi.sub_apply] using
    ((((hasDerivAt_id' t).mul_const (x i)).sub (has_derivative a x ha t)).exp.const_mul (a i))

/-- Theorem 7, Eq. (12). Differentiating the tilted mean gives the tilted variance. -/
theorem second_derivative (t : ℝ) : HasDerivAt (deriv (K a x)) (variance a x t) t := by
  let m := deriv (K a x) t
  have h₁ : ∑ i, tilt a x t i * (x i - m) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_tilt a x ha, one_mul]
    exact sub_eq_zero.mpr (derivative a x ha t).deriv.symm
  have he : variance a x t = ∑ i, tilt a x t i * (x i - m) * x i := by
    calc
      _ = ∑ i, (tilt a x t i * (x i - m) * x i - tilt a x t i * (x i - m) * m) := by
        unfold variance m
        apply sum_congr rfl; intro i _; ring
      _ = _ := by rw [sum_sub_distrib, ← sum_mul, h₁, zero_mul, sub_zero]
  have hm : deriv (K a x) = fun u ↦ ∑ i, tilt a x u i * x i :=
    funext fun u ↦ (derivative a x ha u).deriv
  rw [he, hm]
  exact HasDerivAt.fun_sum fun i _ ↦ (tilt_derivative a x ha t i).mul_const _

/-- Theorem 7, Eq. (12). Nonnegative curvature implies global convexity. -/
theorem convex : ConvexOn ℝ Set.univ (K a x) := by
  apply convexOn_of_deriv2_nonneg' (convex_univ)
  · exact fun t _ ↦ (derivative a x ha t).differentiableAt.differentiableWithinAt
  · exact fun t _ ↦ (second_derivative a x ha t).differentiableAt.differentiableWithinAt
  intro t _
  change 0 ≤ deriv (deriv (K a x)) t
  rw [(second_derivative a x ha t).deriv]
  exact sum_nonneg fun i _ ↦ mul_nonneg (tilt_pos a x ha t i).le (sq_nonneg _)

/-- Theorem 7, Eq. (12). Continuity of the slope justifies the outer integral. -/
theorem continuous_slope : Continuous (deriv (K a x)) :=
  continuous_iff_continuousAt.mpr fun t ↦ (second_derivative a x ha t).continuousAt

/-- Theorem 7, Eq. (12). The finite tilted variance is continuous on the whole line. -/
theorem continuous_variance : Continuous (variance a x) := by
  have hd := continuous_slope a x ha
  have hp (i : ι) : Continuous (fun u ↦ tilt a x u i) :=
    continuous_iff_continuousAt.mpr fun t ↦ (tilt_derivative a x ha t i).continuousAt
  unfold variance
  fun_prop

/-- Theorem 7, Eq. (12). Two integrations recover the exact Kish exponent. -/
theorem ess_integral (ht : ∑ i, a i = 1) :
    ESS a x = exp (-(∫ y in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, variance a x (s + y))) := by
  have hv := continuous_variance a x ha
  have hd := continuous_slope a x ha
  have hi (y : ℝ) : (∫ s in (0 : ℝ)..1, variance a x (s + y)) =
      deriv (K a x) (1 + y) - deriv (K a x) y := by
    have hh (s : ℝ) : HasDerivAt (fun u ↦ deriv (K a x) (u + y)) (variance a x (s + y)) s := by
      simpa only [mul_one, Function.comp_def] using
        (second_derivative a x ha (s + y)).comp s ((hasDerivAt_id' s).add_const y)
    simpa only [zero_add] using integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (fun t _ ↦ hh t) (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hh (y : ℝ) : HasDerivAt (fun u ↦ K a x (1 + u) - K a x u)
      (deriv (K a x) (1 + y) - deriv (K a x) y) y := by
    simpa only [mul_one, Function.comp_def, Pi.sub_def] using
      ((has_derivative a x ha (1 + y)).comp y ((hasDerivAt_id' y).const_add 1)).sub
        (has_derivative a x ha y)
  have hi₂ := integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun t _ ↦ hh t) (Continuous.intervalIntegrable (by fun_prop) _ _)
  have h₀ : K a x 0 = 0 := by simp [K, mgf, ht]
  simp only [hi, hi₂, h₀, add_zero, show (1 : ℝ) + 1 = 2 by norm_num, ess_identity a x ha]
  congr 1; ring

/-- Theorem 7, Eq. (12). Integrate the derivative of `t K′(t) − K(t)`. -/
theorem kl_integral (ht : ∑ i, a i = 1) :
    KL a x = ∫ t in (0 : ℝ)..1, t * variance a x t := by
  have hv := continuous_variance a x ha
  have hh (t : ℝ) : HasDerivAt (fun u ↦ u * deriv (K a x) u - K a x u)
      (t * variance a x t) t := by
    simpa [Pi.sub_def, Pi.mul_def] using
      (((hasDerivAt_id' t).mul (second_derivative a x ha t)).sub (has_derivative a x ha t))
  have he := integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun t _ ↦ hh t) (Continuous.intervalIntegrable (by fun_prop) _ _)
  have h₀ : K a x 0 = 0 := by simp [K, mgf, ht]
  rw [kl_identity a x ha, he]; simp [h₀]

end CertifiedAttention.Tilt
