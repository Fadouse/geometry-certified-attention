module

public import CertifiedAttention.Constants

/-!
# Theorem 11(i) · Eqs. (19)–(20)

These uniform finite averages are taken over a nonempty node. For unnormalized weights `boltz
x`, the coefficient of variation `cv` is the node’s chi-square factor `χ`, not its square.
-/

@[expose] public section
noncomputable section
namespace CertifiedAttention.Node
open Finset Real
variable {J : Type*} [Fintype J]

def avg (x : J → ℝ) := (∑ i, x i) / Fintype.card J

def rms (x : J → ℝ) := √(avg fun i ↦ x i ^ 2)

def cv (x : J → ℝ) := √(avg (fun i ↦ x i ^ 2) / avg x ^ 2 - 1)

def boltz (x : J → ℝ) (i : J) := exp (x i)

def kappa (x : J → ℝ) := log (avg (boltz x))

/-- Theorem 11(i), Eq. (19). Pointwise inequalities pass to the uniform average. -/
theorem avg_mono {x y : J → ℝ} (h : ∀ i, x i ≤ y i) : avg x ≤ avg y :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ ↦ h i) (by positivity)

/-- Theorem 11(i), Eq. (19). Averages of nonnegative observables are nonnegative. -/
theorem avg_nonneg {x : J → ℝ} (h : ∀ i, 0 ≤ x i) : 0 ≤ avg x :=
  div_nonneg (sum_nonneg (fun i _ ↦ h i)) (by positivity)

/-- Theorem 11(i), Eq. (21). Split the constant, linear and remainder contributions by additivity. -/
theorem avg_add (x y : J → ℝ) : avg (fun i ↦ x i + y i) = avg x + avg y := by
  rw [avg, sum_add_distrib, add_div]; rfl

/-- Theorem 11(i), Eq. (19). Subtract averages when centering a finite observable. -/
theorem avg_sub (x y : J → ℝ) : avg (fun i ↦ x i - y i) = avg x - avg y := by
  rw [avg, sum_sub_distrib, sub_div]; rfl

/-- Theorem 11(i), Eq. (19). A common scalar factors out of the uniform average. -/
theorem avg_mul (a : ℝ) (x : J → ℝ) : avg (fun i ↦ a * x i) = a * avg x := by
  rw [avg, ← mul_sum, mul_div_assoc]; rfl

/-- Theorem 11(i), Eq. (19). The square of RMS is the second moment. -/
theorem rms_sq (x : J → ℝ) : rms x ^ 2 = avg (fun i ↦ x i ^ 2) :=
  sq_sqrt (avg_nonneg (fun _ ↦ sq_nonneg _))

variable [Nonempty J]

/-- Theorem 11(i), Eq. (19). A nonempty block preserves a constant under averaging. -/
theorem avg_const (c : ℝ) : avg (fun _ : J ↦ c) = c := by
  simp [avg, Fintype.card_ne_zero]

/-- Theorem 11(i), Eq. (20). A uniform upper bound also bounds the mean. -/
theorem avg_le {x : J → ℝ} {c : ℝ} (h : ∀ i, x i ≤ c) : avg x ≤ c :=
  (avg_mono (y := fun _ ↦ c) h).trans_eq (avg_const c)

/-- Theorem 12(b.iv), Eq. (30). A pointwise lower bound passes to the symmetric leaf average. -/
theorem le_avg {x : J → ℝ} {c : ℝ} (h : ∀ i, c ≤ x i) : c ≤ avg x :=
  (avg_const (J := J) c).symm.le.trans (avg_mono h)

/-- Theorem 12(a.i), Eq. (23). The score radius bounds RMS. -/
theorem rms_bound {x : J → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, |x i| ≤ c) : rms x ≤ c := by
  rw [rms, sqrt_le_iff]
  exact ⟨hc, avg_le fun i ↦ by simpa using pow_le_pow_left₀ (abs_nonneg _) (h i) 2⟩

/-- Theorem 11(i), Eq. (19). Expand the variance around the uniform mean. -/
theorem variance (x : J → ℝ) :
    avg (fun i ↦ (x i - avg x) ^ 2) = avg (fun i ↦ x i ^ 2) - avg x ^ 2 := by
  have he (i : J) : (x i - avg x) ^ 2 = x i ^ 2 - (2 * avg x) * x i + avg x ^ 2 := by ring
  simp only [he, avg_add, avg_sub, avg_mul, avg_const]
  ring

/-- Theorem 11(i), Eq. (19). The second moment dominates the squared mean. -/
theorem variance_nonneg (x : J → ℝ) : avg x ^ 2 ≤ avg (fun i ↦ x i ^ 2) := by
  rw [← sub_nonneg, ← variance]
  exact avg_nonneg (fun i ↦ sq_nonneg _)

/-- Theorem 11(i), Eq. (19). The average unnormalized weight is positive. -/
theorem boltz_pos (x : J → ℝ) : 0 < avg (boltz x) :=
  div_pos (sum_pos (fun _ _ ↦ exp_pos _) univ_nonempty) (by positivity)

/-- Eqs. (4), (19). Exponentiating the centered CGF gives the average exponential weight. -/
theorem exp_kappa (x : J → ℝ) : exp (kappa x) = avg (boltz x) := exp_log (boltz_pos x)

/-- Theorem 11(i), Eq. (19). Squaring the weights doubles the score tilt. -/
theorem boltz_sq (x : J → ℝ) : avg (fun i ↦ boltz x i ^ 2) = exp (kappa (fun i ↦ 2 * x i)) := by
  rw [exp_kappa]
  congr 1; funext i
  rw [boltz, boltz, two_mul, exp_add, sq]

/-- Theorem 11(i), Eq. (19). Express squared coefficient of variation through the two moments. -/
theorem cv_sq {f : J → ℝ} (h : 0 < avg f) : cv f ^ 2 = avg (fun i ↦ f i ^ 2) / avg f ^ 2 - 1 := by
  rw [cv, sq_sqrt]
  rw [sub_nonneg, le_div_iff₀ (by positivity), one_mul]
  exact variance_nonneg _

/-- Theorem 11(i), Eq. (19). Normalize the RMS fluctuation by the mean. -/
theorem cv_rms {f : J → ℝ} (h : 0 < avg f) :
    (avg f)⁻¹ * rms (fun i ↦ f i - avg f) = cv f := by
  have he (a : ℝ) : a / avg f ^ 2 - 1 = (a - avg f ^ 2) / avg f ^ 2 := by
    rw [sub_div, div_self (pow_ne_zero 2 h.ne')]
  rw [rms, variance, cv, ← div_eq_inv_mul, he, sqrt_div (sub_nonneg.mpr (variance_nonneg f)),
    sqrt_sq h.le]

/-- Theorem 11(i), Eq. (19). Identify chi squared with the normalized participation sum and the CGF
gap. -/
theorem chi_identity (x : J → ℝ) :
    cv (boltz x) ^ 2 = Fintype.card J * (∑ i, prob x univ i ^ 2) - 1 ∧
    cv (boltz x) ^ 2 = exp (kappa (fun i ↦ 2 * x i) - 2 * kappa x) - 1 := by
  rw [cv_sq (boltz_pos x)]
  constructor
  · unfold prob mass avg boltz
    simp only [div_pow, ← sum_div]
    have hm := mass_pos x univ univ_nonempty
    unfold mass at hm
    have hc : (0 : ℝ) < Fintype.card J := by positivity
    field_simp
  · rw [boltz_sq, exp_sub, two_mul (kappa x), exp_add, exp_kappa x, sq]

/-- Theorem 11(i), Eq. (20). Unit total probability bounds chi by the square root of the block size
minus one. -/
theorem chi_card (x : J → ℝ) : cv (boltz x) ≤ √(Fintype.card J - 1 : ℝ) := by
  have hh := sum_sq_le_sq_sum_of_nonneg (s := univ)
    (fun i _ ↦ (prob_pos x univ univ_nonempty i).le)
  rw [sum_prob x univ univ_nonempty, one_pow] at hh
  have h0 : 0 ≤ cv (boltz x) := sqrt_nonneg _
  have hsq : cv (boltz x) ^ 2 ≤ Fintype.card J - (1 : ℝ) := by
    rw [(chi_identity x).1]
    exact sub_le_sub_right (mul_le_of_le_one_right (by positivity) hh) _
  simpa only [sqrt_sq h0] using sqrt_le_sqrt hsq

/-- Theorem 11(i), Eq. (20). Kantorovich's inequality for the symmetric envelope, before using any
CGF. -/
theorem chi_sinh (x : J → ℝ) {θ : ℝ} (hθ : 0 ≤ θ) (h : ∀ i, |x i| ≤ θ) :
    cv (boltz x) ≤ sinh θ := by
  let f := boltz x
  have hp (i : J) : f i ^ 2 ≤ (2 * cosh θ) * f i - 1 := by
    obtain ⟨hl, hu⟩ := abs_le.mp (h i)
    have he : exp (-θ) * exp θ = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    have ht := mul_nonneg (sub_nonneg.mpr (exp_le_exp.mpr hu))
      (sub_nonneg.mpr (exp_le_exp.mpr hl))
    rw [cosh_eq]; unfold f boltz; nlinarith
  have hav := avg_mono hp
  rw [avg_sub, avg_mul, avg_const] at hav
  have hm : 0 < avg f := boltz_pos x
  change cv f ≤ sinh θ
  rw [cv, sqrt_le_iff, sinh_sq]
  refine ⟨sinh_nonneg_iff.mpr hθ, ?_⟩
  rw [sub_le_sub_iff_right, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (cosh θ * avg f - 1)]

/-- Theorem 11(i), Eq. (20). Use the two CGF brackets in the doubling gap. -/
theorem chi_cgf (x : J → ℝ) {l u₂ : ℝ} (hl : l ≤ kappa x)
    (hu : kappa (fun i ↦ 2 * x i) ≤ u₂) : cv (boltz x) ≤ √(exp (u₂ - 2 * l) - 1) := by
  have hsq : cv (boltz x) ^ 2 ≤ exp (u₂ - 2 * l) - 1 := by
    rw [(chi_identity x).2]
    exact sub_le_sub_right (exp_le_exp.mpr (by linarith)) _
  simpa only [sqrt_sq (show 0 ≤ cv (boltz x) from sqrt_nonneg _)] using sqrt_le_sqrt hsq

end CertifiedAttention.Node
