module

public import CertifiedAttention.Potential

/-!
# Theorem 7 · Eq. (12)

The functions `a` and `x` give the positive anchor probabilities and the score shifts. The
tilt parameter `t` runs over the real line, with `t = 1` the target distribution.
-/

@[expose] public section
noncomputable section
namespace CertifiedAttention.Tilt
open Finset Real
variable {ι : Type*} [Fintype ι] (a x : ι → ℝ)

def mgf (t : ℝ) := ∑ i, a i * exp (t * x i)
def K (t : ℝ) := log (mgf a x t)
def tilt (t : ℝ) (i : ι) := a i * exp (t * x i) / mgf a x t
def ESS := (∑ i, a i * (tilt a x 1 i / a i) ^ 2)⁻¹
def KL := ∑ i, tilt a x 1 i * log (tilt a x 1 i / a i)

variable [Nonempty ι] (ha : ∀ i, 0 < a i)
include ha

/-- Theorem 7, Eq. (12). The anchor moment generating function is strictly positive at every tilt. -/
theorem mgf_pos (t : ℝ) : 0 < mgf a x t :=
  sum_pos (fun i _ ↦ mul_pos (ha i) (exp_pos _)) univ_nonempty

/-- Theorem 7, Eq. (12). Exponential tilting preserves strictly positive probabilities. -/
theorem tilt_pos (t : ℝ) (i : ι) : 0 < tilt a x t i :=
  div_pos (mul_pos (ha i) (exp_pos _)) (mgf_pos a x ha _)

/-- Theorem 7, Eq. (12). The tilted law is normalized. -/
theorem sum_tilt (t : ℝ) : ∑ i, tilt a x t i = 1 := by
  unfold tilt
  rw [← sum_div]; exact div_self (mgf_pos a x ha t).ne'

/-- Theorem 7, Eq. (12). The CGF slope is the tilted expectation of the shift. -/
theorem derivative (t : ℝ) : HasDerivAt (K a x) (∑ i, tilt a x t i * x i) t := by
  have d : HasDerivAt (mgf a x) (∑ i, a i * (exp (t * x i) * x i)) t := by
    apply HasDerivAt.fun_sum
    intro i _
    simpa using (((hasDerivAt_id' t).mul_const (x i)).exp.const_mul (a i))
  unfold K
  simpa only [tilt, div_mul_eq_mul_div, sum_div, mul_assoc] using
    d.log (mgf_pos a x ha t).ne'

/-- Theorem 7, Eq. (12). Kish's effective sample fraction is the exponential of the negative
doubling gap. -/
theorem ess_identity : ESS a x = exp (2 * K a x 1 - K a x 2) := by
  have h := mgf_pos a x ha 1
  have hr (i : ι) : tilt a x 1 i / a i = exp (x i) / mgf a x 1 := by
    have := ha i
    rw [tilt, one_mul]; field_simp
  have hsum : ∑ i, a i * (tilt a x 1 i / a i) ^ 2 = mgf a x 2 / mgf a x 1 ^ 2 := by
    rw [show mgf a x 2 = ∑ i, a i * exp (2 * x i) from rfl, sum_div]
    apply sum_congr rfl
    intro i _
    rw [hr, div_pow, two_mul, exp_add]; ring
  rw [ESS, hsum, inv_div, K, K, exp_sub, two_mul, exp_add,
    exp_log h, exp_log (mgf_pos a x ha 2), sq]

/-- Theorem 7, Eq. (12). The second moment of a normalized likelihood ratio is at least one. -/
theorem ess_le_one (ht : ∑ i, a i = 1) : ESS a x ≤ 1 := by
  have hh (i : ι) : 2 * tilt a x 1 i - a i ≤ a i * (tilt a x 1 i / a i) ^ 2 := by
    have e : a i * (tilt a x 1 i / a i) = tilt a x 1 i := mul_div_cancel₀ _ (ha i).ne'
    nlinarith [mul_nonneg (ha i).le (sq_nonneg (tilt a x 1 i / a i - 1))]
  have h := sum_le_sum (s := univ) (fun i _ ↦ hh i)
  rw [sum_sub_distrib, ← mul_sum, sum_tilt a x ha, ht] at h
  unfold ESS
  exact inv_le_one_of_one_le₀ (by linarith)

/-- Theorem 7, Eq. (12). The chord from zero to two lies above the CGF at one. -/
theorem doubling_gap (ht : ∑ i, a i = 1) : 2 * K a x 1 ≤ K a x 2 := by
  have h := ess_le_one a x ha ht
  rwa [ess_identity a x ha, exp_le_one_iff, sub_nonpos] at h

/-- Theorem 7, Eq. (12). Relative entropy equals the endpoint slope minus the CGF. -/
theorem kl_identity : KL a x = deriv (K a x) 1 - K a x 1 := by
  have hr (i : ι) : log (tilt a x 1 i / a i) = x i - K a x 1 := by
    have hi := ha i
    have h := mgf_pos a x ha 1
    rw [tilt, one_mul, log_div (by positivity) hi.ne', log_div (by positivity) h.ne',
      log_mul hi.ne' (exp_pos _).ne', log_exp, K]; ring
  simp only [KL, hr, mul_sub, sum_sub_distrib, ← sum_mul, sum_tilt a x ha, one_mul,
    (derivative a x ha 1).deriv]

/-- Theorem 7, Eq. (12). The tangent bound on log proves nonnegativity of KL. -/
theorem kl_nonneg (ht : ∑ i, a i = 1) : 0 ≤ KL a x := by
  have hp (i : ι) : tilt a x 1 i - a i ≤ tilt a x 1 i * log (tilt a x 1 i / a i) := by
    have hi := ha i
    have h := tilt_pos a x ha 1 i
    have e := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hi h)) h.le
    rw [log_div hi.ne' h.ne', mul_sub _ (_ / _) _, mul_div_cancel₀ _ h.ne'] at e
    rw [log_div h.ne' hi.ne']
    linarith
  have hh := sum_le_sum (s := univ) (fun i _ ↦ hp i)
  rwa [sum_sub_distrib, sum_tilt a x ha, ht, sub_self] at hh

end CertifiedAttention.Tilt
