module

public import CertifiedAttention.Moments
public import CertifiedAttention.ValueEscape

/-!
# Theorem 11(i) · Eqs. (20)–(21a)

The operator `R` takes coefficients to combinations of centered values. For centered scores
`x`, `response R x` is the mixed covariance applied to the query. The term `offset R x` is the
difference between the Gibbs and uniform means.
-/

@[expose] public section
noncomputable section
namespace CertifiedAttention.Node
open Finset Real Values
variable {J : Type*} [Fintype J] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (R : Weights J →L[ℝ] E)

def sigma := ‖R‖ / √(Fintype.card J : ℝ)
def response (x : J → ℝ) := (Fintype.card J : ℝ)⁻¹ • R (WithLp.toLp 2 x)
def offset (x : J → ℝ) := (avg (boltz x))⁻¹ • response R (boltz x)
def xi (s : ℝ) := exp s - 1 - s
def midpoint (l u : ℝ) := (exp (-l) + exp (-u)) / 2

/-- Theorem 11(i), Eq. (20). The scaled value operator norm is nonnegative. -/
theorem sigma_nonneg : 0 ≤ sigma R := by unfold sigma; positivity

/-- Theorem 11(i), Eq. (21). Write the mixed response as a uniform average of weighted rows. -/
theorem response_sum (x : J → ℝ) :
    response R x = (Fintype.card J : ℝ)⁻¹ • ∑ j, x j • row R j := by
  rw [response, row_expansion]

/-- Theorem 11(i), Eqs. (20)–(21). Centering the values removes every constant coefficient shift. -/
theorem response_shift (hc : ∑ j, row R j = 0) (x : J → ℝ) (a : ℝ) :
    response R (fun i ↦ x i - a) = response R x := by
  rw [response_sum, response_sum]
  simp only [sub_smul, sum_sub_distrib, ← smul_sum, hc, smul_zero, sub_zero]

/-- Theorem 11(i), Eq. (21). Split the linear and remainder responses. -/
theorem response_add (x y : J → ℝ) :
    response R (fun i ↦ x i + y i) = response R x + response R y := by
  simp only [response_sum, add_smul, sum_add_distrib, smul_add]

/-- Theorem 12(a.i), Eq. (23). Cauchy–Schwarz bounds operator norm by Frobenius norm. -/
theorem op_le_frobenius : ‖R‖ ≤ √(∑ j, ‖row R j‖ ^ 2) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (sqrt_nonneg _)
  intro x
  rw [row_expansion]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul, EuclideanSpace.norm_eq]
  rw [mul_comm]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- Theorem 12(a.i), Eq. (23). Value spread is bounded by the RMS length of the centered rows. -/
theorem sigma_le_rms : sigma R ≤ √(avg fun j ↦ ‖row R j‖ ^ 2) := by
  rw [sigma, avg, sqrt_div (by positivity)]
  exact div_le_div_of_nonneg_right (op_le_frobenius R) (sqrt_nonneg _)

variable [Nonempty J]

/-- Theorem 11(i), Eqs. (20)–(21). Apply the operator norm to the normalized mixed response. -/
theorem response_bound (x : J → ℝ) : ‖response R x‖ ≤ sigma R * rms x := by
  rw [response, norm_smul_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (R.le_opNorm _) (by positivity)).trans_eq ?_
  rw [sigma, rms, avg, sqrt_div (by positivity), EuclideanSpace.norm_eq]
  simp only [norm_eq_abs, sq_abs]
  rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity)]; ring

/-- Theorem 11(i), Eq. (20). Recover the exact Gibbs mean from a baseline and centered response. -/
theorem mean_offset (x : J → ℝ) (b : E) :
    mean x univ (fun j ↦ b + row R j) = b + offset R x := by
  simp only [mean, smul_add, sum_add_distrib, ← sum_smul, sum_prob x univ univ_nonempty, one_smul]
  rw [offset, response_sum, avg, inv_div, ← mul_smul, div_mul_eq_mul_div,
    mul_inv_cancel₀ (by positivity : (Fintype.card J : ℝ) ≠ 0), one_div]
  simp only [smul_sum, smul_smul, prob, mass, boltz, div_eq_inv_mul]

/-- Theorem 11(i), Eq. (20). The order-zero error is bounded by value spread times chi. -/
theorem zero_order (x : J → ℝ) (hc : ∑ j, row R j = 0) :
    ‖offset R x‖ ≤ sigma R * cv (boltz x) := by
  have h := boltz_pos x
  rw [offset, norm_smul_of_nonneg (inv_nonneg.mpr h.le), ← cv_rms h,
      ← response_shift R hc (boltz x) (avg (boltz x))]
  refine (mul_le_mul_of_nonneg_left (response_bound R _) (by positivity)).trans_eq ?_
  ring

/-- Theorem 11(i), Eq. (20). Use the minimum of the CGF, symmetric envelope and cardinality bounds. -/
theorem zero_certificate (x : J → ℝ) (hc : ∑ j, row R j = 0) {θ l u₂ : ℝ}
    (hθ : 0 ≤ θ) (hx : ∀ j, |x j| ≤ θ) (hl : l ≤ kappa x)
    (hu : kappa (fun j ↦ 2 * x j) ≤ u₂) :
    ‖offset R x‖ ≤ sigma R * min (√(exp (u₂ - 2 * l) - 1))
      (min (sinh θ) (√(Fintype.card J - 1 : ℝ))) := by
  exact (zero_order R x hc).trans (mul_le_mul_of_nonneg_left
    (le_min (chi_cgf x hl hu) (le_min (chi_sinh x hθ hx) (chi_card x))) (sigma_nonneg R))

/-- Theorem 11(i), Eq. (21). No division by the score range is needed; this includes the constant
case. -/
theorem centered_remainder (x : J → ℝ) (hc : ∑ j, row R j = 0) {B : ℝ} (hb : 0 ≤ B)
    (hr : ∀ j, xi (x j) ∈ Set.Icc 0 B) :
    ‖response R (fun j ↦ xi (x j))‖ ≤ sigma R * (B / 2) := by
  rw [← response_shift R hc _ (B / 2)]
  refine (response_bound R _).trans (mul_le_mul_of_nonneg_left ?_ (sigma_nonneg R))
  apply rms_bound (by positivity)
  intro i
  exact abs_le.mpr ⟨by linarith [(hr i).1], by linarith [(hr i).2]⟩

/-- Theorem 11(i), Eq. (21). Separate the uncertain linear coefficient from the nonlinear remainder. -/
theorem split_offset (x : J → ℝ) (hc : ∑ j, row R j = 0) (a : ℝ) :
    offset R x - a • response R x = (exp (-kappa x) - a) • response R x +
      exp (-kappa x) • response R (fun i ↦ xi (x i)) := by
  have he (i : J) : boltz x i - 1 = x i + xi (x i) := by rw [boltz, xi]; ring
  rw [offset, ← response_shift R hc (boltz x) 1, exp_neg, exp_kappa]
  simp only [he, response_add]
  module

/-- Theorem 11(i), Eq. (21). Both first-order prices use the same midpoint coefficient. -/
theorem midpoint_gap {l u k : ℝ} (hl : l ≤ k) (hu : k ≤ u) :
    |exp (-k) - midpoint l u| ≤ (exp (-l) - exp (-u)) / 2 := by
  have h₁ := exp_le_exp.mpr (neg_le_neg hl)
  have h₂ := exp_le_exp.mpr (neg_le_neg hu)
  unfold midpoint
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Theorem 11(i), Eq. (21). The midpoint coefficient and centered remainder give the first-order
Cauchy–Schwarz price used by Algorithm 2. -/
theorem first_certificate (x : J → ℝ) (hc : ∑ j, row R j = 0) {l u B : ℝ}
    (hl : l ≤ kappa x) (hu : kappa x ≤ u) (hb : 0 ≤ B) (hr : ∀ i, xi (x i) ∈ Set.Icc 0 B) :
    ‖offset R x - midpoint l u • response R x‖ ≤
      (exp (-l) - exp (-u)) / 2 * ‖response R x‖ + sigma R * exp (-l) * B / 2 := by
  have h₁ := exp_le_exp.mpr (neg_le_neg hl)
  rw [split_offset R x hc]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (midpoint_gap hl hu) (norm_nonneg _)
  · rw [norm_smul_of_nonneg (exp_pos _).le]
    exact (mul_le_mul h₁ (centered_remainder R x hc hb hr) (norm_nonneg _) (exp_pos _).le).trans_eq
      (by ring)

/-- Theorem 11(i), Eq. (21a). The mass of the nonnegative Taylor remainder is known
from the centred log partition function, without a score envelope. -/
theorem xi_average (x : J → ℝ) (hx : avg x = 0) :
    avg (fun i ↦ xi (x i)) = exp (kappa x) - 1 := by
  rw [exp_kappa]
  unfold boltz
  simp only [xi, avg_sub, avg_const, hx, sub_zero]

omit [Nonempty J] in
/-- Theorem 11(i), Eq. (21a). If a centred radius is not stored, the value bound and
stored mean give a valid replacement. -/
theorem radius_from_bound (b : E) {M : ℝ} (h : ∀ i, ‖b + row R i‖ ≤ M) (i : J) :
    ‖row R i‖ ≤ M + ‖b‖ := by
  have ht := norm_sub_le (b + row R i) b
  rw [add_sub_cancel_left] at ht
  exact ht.trans (add_le_add_left (h i) _)

omit [Nonempty J] in
/-- Theorem 11(i), Eq. (21a). Nonnegative coefficients pair their ℓ¹ mass with a uniform
radius bound on the centred values. -/
theorem positive_response (w : J → ℝ) (hw : ∀ i, 0 ≤ w i) {B : ℝ}
    (hr : ∀ i, ‖row R i‖ ≤ B) : ‖response R w‖ ≤ B * avg w := by
  have h : ‖∑ i, w i • row R i‖ ≤ ∑ i, w i * B := by
    refine (norm_sum_le _ _).trans (sum_le_sum ?_)
    intro i _
    rw [norm_smul_of_nonneg (hw i)]
    exact mul_le_mul_of_nonneg_left (hr i) (hw i)
  rw [response_sum, norm_smul_of_nonneg (by positivity), avg]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  rw [← sum_mul]; ring

/-- Theorem 11(i), Eq. (21a). Exact normalization turns the entire remainder mass into
`1 − exp (−κ)`. -/
theorem positive_remainder (x : J → ℝ) (hx : avg x = 0) {B : ℝ} (hr : ∀ i, ‖row R i‖ ≤ B) :
    ‖exp (-kappa x) • response R (fun i ↦ xi (x i))‖ ≤ B * (1 - exp (-kappa x)) := by
  have hp (i : J) : 0 ≤ xi (x i) := by unfold xi; linarith [add_one_le_exp (x i)]
  have h := positive_response R _ hp hr
  rw [xi_average x hx] at h
  rw [norm_smul_of_nonneg (exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans_eq ?_
  rw [exp_neg]
  field_simp

/-- Theorem 11(i), Eq. (21a). Exact-CGF form for the Gibbs mean, baseline `b` and mixed
response `Σ_VK q`. The radius may be any upper bound, not necessarily the maximum. -/
theorem radius_exact (x : J → ℝ) (b : E) (hc : ∑ i, row R i = 0) (hx : avg x = 0)
    {B : ℝ} (hr : ∀ i, ‖row R i‖ ≤ B) :
    ‖mean x univ (fun i ↦ b + row R i) - b - exp (-kappa x) • response R x‖ ≤
      B * (1 - exp (-kappa x)) := by
  rw [mean_offset, add_sub_cancel_left, split_offset R x hc, sub_self, zero_smul, zero_add]
  exact positive_remainder R x hx hr

/-- Theorem 11(i), Eq. (21a). Bracketed first-order price with the same estimate as (21),
but using the value radius and upper CGF in place of the Cauchy–Schwarz term. -/
theorem radius_bracket (x : J → ℝ) (b : E) (hc : ∑ i, row R i = 0) (hx : avg x = 0)
    {B l u : ℝ} (hr : ∀ i, ‖row R i‖ ≤ B) (hl : l ≤ kappa x) (hu : kappa x ≤ u) :
    ‖mean x univ (fun i ↦ b + row R i) - b - midpoint l u • response R x‖ ≤
      (exp (-l) - exp (-u)) / 2 * ‖response R x‖ + B * (1 - exp (-u)) := by
  have hb : 0 ≤ B := (norm_nonneg _).trans (hr (Classical.arbitrary J))
  rw [mean_offset, add_sub_cancel_left, split_offset R x hc]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (midpoint_gap hl hu) (norm_nonneg _)
  · exact (positive_remainder R x hx hr).trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (exp_le_exp.mpr (neg_le_neg hu)) _) hb)

omit [Nonempty J] in
/-- Product-lattice corollary to Theorem 12, Eq. (21a). The constant response is precisely
the stored arithmetic mean of the raw values. -/
theorem constant_response : response R (fun _ ↦ 1) =
    (Fintype.card J : ℝ)⁻¹ • ∑ i, row R i := by
  simp only [response_sum, one_smul]

/-- Product-lattice corollary to Theorem 12, Eq. (21a). Pairing with a centred score
is invariant under translation of all values; the raw response still equals `Σ_VK q`. -/
theorem mixed_translation (x : J → ℝ) (hx : avg x = 0) (b : E) :
    (Fintype.card J : ℝ)⁻¹ • ∑ i, x i • (row R i - b) = response R x := by
  have hz : ∑ i, x i = 0 := (div_eq_zero_iff.mp hx).resolve_right (by positivity)
  rw [response_sum]
  simp only [smul_sub, sum_sub_distrib, ← sum_smul, hz, zero_smul, sub_zero]

/-- Product-lattice corollary to Theorem 12, Eq. (21a). Using uncentred values scales
the mean and the linear response together; the residual is exactly the positive remainder. -/
theorem raw_remainder (x : J → ℝ) :
    mean x univ (row R) - exp (-kappa x) • (response R (fun _ ↦ 1) + response R x) =
      exp (-kappa x) • response R (fun i ↦ xi (x i)) := by
  have he : boltz x = fun i ↦ 1 + x i + xi (x i) := by
    funext i; rw [boltz, xi]; ring
  have h : mean x univ (row R) = exp (-kappa x) • response R (boltz x) := by
    simpa only [zero_add, offset, exp_neg, exp_kappa] using mean_offset R x 0
  rw [h, he, response_add, response_add, smul_add, add_sub_cancel_left]

/-- Product-lattice corollary to Theorem 12. No balance assumption on the values is
needed if their stored mean is also multiplied by the exact inverse mass factor. -/
theorem raw_radius_exact (x : J → ℝ) (hx : avg x = 0) {M : ℝ} (hr : ∀ i, ‖row R i‖ ≤ M) :
    ‖mean x univ (row R) - exp (-kappa x) • (response R (fun _ ↦ 1) + response R x)‖ ≤
      M * (1 - exp (-kappa x)) := by
  rw [raw_remainder]
  exact positive_remainder R x hx hr

/-- Theorem 11(i), Eq. (21). With `k = v = ±1` the regression residual vanishes but the
order-one closure still differs from the Gibbs mean for every positive query. -/
theorem affine_gap {q : ℝ} (hq : 0 < q) : q / cosh q < tanh q := by
  rw [tanh_eq_sinh_div_cosh]
  exact div_lt_div_of_pos_right (self_lt_sinh_iff.mpr hq) (cosh_pos _)

end CertifiedAttention.Node
