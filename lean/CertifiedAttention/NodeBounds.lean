module

public import CertifiedAttention.Closure

/-!
# Theorem 12(a.i) · Eq. (23)

The spectral value spread is controlled by a radius or a Lipschitz bound. In the scalar
estimates `s` bounds that spread, `g` bounds the mixed response norm, and `B` bounds the
exponential remainder.
-/

@[expose] public section
noncomputable section
namespace CertifiedAttention.Node
open Finset Real Values CertifiedAttention.Small
open scoped RealInnerProductSpace

section Values
variable {J : Type*} [Fintype J] [Nonempty J]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [Nonempty J] in
/-- Theorem 12(a.i), Eq. (23). Centering cancels the cross term with a constant vector. -/
theorem avg_inner_zero (r : J → E) (h : ∑ j, r j = 0) (b : E) :
    avg (fun i ↦ ⟪b, r i⟫) = 0 := by rw [avg, ← inner_sum, h, inner_zero_right, zero_div]

/-- Theorem 12(a.i), Eq. (23). The mean squared pair distance is twice the centered second moment. -/
theorem pairwise_variance (r : J → E) (h : ∑ j, r j = 0) :
    avg (fun i ↦ avg (fun j ↦ ‖r i - r j‖ ^ 2)) = 2 * avg (fun i ↦ ‖r i‖ ^ 2) := by
  simp only [norm_sub_sq_real, avg_add, avg_sub, avg_mul, avg_const, avg_inner_zero r h,
    mul_zero, sub_zero]
  rw [two_mul]

/-- Theorem 12(a.i), Eq. (23). Popoviciu's inequality for a centred scalar projection. -/
theorem directional_spread (f : J → ℝ) (hc : ∑ i, f i = 0) {D : ℝ}
    (hd : ∀ i j, f i - f j ≤ D) : ∑ i, f i ^ 2 ≤ Fintype.card J * (D / 2) ^ 2 := by
  obtain ⟨j, _, hj⟩ := exists_min_image univ f univ_nonempty
  have h (i : J) : f i ^ 2 ≤ (2 * f j + D) * f i - f j * (f j + D) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (hj i (mem_univ i))) (sub_nonneg.mpr (hd i j))]
  have he := sum_le_sum (s := univ) fun i _ ↦ h i
  rw [sum_sub_distrib, ← mul_sum, hc, sum_const, card_univ, nsmul_eq_mul] at he
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card J)) (sq_nonneg (f j + D / 2))]

variable (R : Weights J →L[ℝ] E) (hc : ∑ j, row R j = 0)
include hc

/-- Theorem 12(a.i), Eq. (23). A uniform value bound controls the centered spectral spread. -/
theorem sigma_bounded (b : E) {M : ℝ} (hm : 0 ≤ M) (h : ∀ i, ‖b + row R i‖ ≤ M) :
    sigma R ≤ M := by
  have hav := avg_le (fun i ↦ pow_le_pow_left₀ (norm_nonneg _) (h i) 2)
  simp only [norm_add_sq_real, avg_add, avg_mul, avg_const, avg_inner_zero _ hc] at hav
  exact (sigma_le_rms R).trans (sqrt_le_iff.mpr ⟨hm, by nlinarith [sq_nonneg ‖b‖]⟩)

/-- Theorem 12(a.i), Eq. (23). The spectral spread is at most half the value diameter. -/
theorem sigma_diameter {D : ℝ} (hd : 0 ≤ D) (h : ∀ i j, ‖row R i - row R j‖ ≤ D) :
    sigma R ≤ D / 2 := by
  rw [sigma, div_le_iff₀ (by positivity)]
  apply R.opNorm_le_bound (by positivity)
  intro p
  let f := fun i ↦ ⟪R p, row R i⟫
  have hf : ∑ i, f i = 0 := by unfold f; rw [← inner_sum, hc, inner_zero_right]
  have hr (i j : J) : f i - f j ≤ ‖R p‖ * D := by
    unfold f
    rw [← inner_sub_right]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (h i j) (norm_nonneg _))
  have hb := sqrt_le_sqrt (directional_spread f hf hr)
  rw [sqrt_mul (by positivity), sqrt_sq (by positivity)] at hb
  have he : ‖R p‖ ^ 2 = ∑ i, p i * f i := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rhs; rw [row_expansion]
    simp only [inner_sum, real_inner_smul_right, f]
  have hs : √(∑ i, p i ^ 2) = ‖p‖ := by simp [EuclideanSpace.norm_eq]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt univ p.ofLp f
  rw [← he, hs] at hcs
  rcases (norm_nonneg (R p)).eq_or_lt with hz | hp
  · rw [← hz]; positivity
  apply le_of_mul_le_mul_left _ hp
  linarith [hcs.trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))]

/-- Theorem 12(a.i), Eq. (23). Lipschitz values gain one order with the sharp factor `1/2`. -/
theorem sigma_lipschitz {K : Type*} [PseudoMetricSpace K] (k : J → K) {L Δ : ℝ}
    (hl : 0 ≤ L) (hd : 0 ≤ Δ) (hk : ∀ i j, dist (k i) (k j) ≤ Δ)
    (hv : ∀ i j, ‖row R i - row R j‖ ≤ L * dist (k i) (k j)) :
    sigma R ≤ L * Δ / 2 := by
  exact sigma_diameter R hc (mul_nonneg hl hd) fun i j ↦
    (hv i j).trans (mul_le_mul_of_nonneg_left (hk i j) hl)
end Values

/-- Theorem 11(i), Eq. (21). The remainder bound is attained at an endpoint of the score interval. -/
theorem xi_endpoints {l u x : ℝ} (hl : l ≤ x) (hu : x ≤ u) :
    xi x ∈ Set.Icc 0 (max (xi l) (xi u)) := by
  refine ⟨by unfold xi; linarith [add_one_le_exp x], ?_⟩
  rcases (hl.trans hu).eq_or_lt with he | he
  · have : x = l := by linarith
    rw [this]; exact le_max_left _ _
  let a := (u - x) / (u - l)
  let b := (x - l) / (u - l)
  have hp : 0 < u - l := by linarith
  have ha : 0 ≤ a := div_nonneg (by linarith) hp.le
  have hb : 0 ≤ b := div_nonneg (by linarith) hp.le
  have hab : a + b = 1 := by unfold a b; field_simp; ring
  have hx : a * l + b * u = x := by unfold a b; field_simp; ring
  have hc := convexOn_exp.2 (Set.mem_univ l) (Set.mem_univ u) ha hb hab
  simp only [smul_eq_mul, hx] at hc
  calc
    _ ≤ a * xi l + b * xi u := by unfold xi; linarith
    _ ≤ a * max (xi l) (xi u) + b * max (xi l) (xi u) :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
    _ = _ := by rw [← add_mul, hab, one_mul]

/-- Theorem 12(a.i), Eq. (23). Linear local error from order-zero closure. -/
theorem zero_cost {s θ : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ θ) (h1 : θ ≤ 1) :
    s * sinh θ ≤ 1.1753 * s * θ := by
  exact (mul_le_mul_of_nonneg_left (sinh_bound ht h1) hs).trans_eq (by ring)

/-- Theorem 12(a.i), Eq. (23). Local alternative using the score spread rather than the full radius. -/
theorem spread_cost {l u₂ s σ : ℝ} (hl : 0 ≤ l) (hs : 0 ≤ s) (hσ : 0 ≤ σ)
    (hu : exp u₂ ≤ 1 + 4 * σ ^ 2 * Bennett.phi 2) :
    s * √(exp (u₂ - 2 * l) - 1) ≤ 2.096 * s * σ := by
  have hphi := Bennett.exp_remainder 2
  have hh : exp (u₂ - 2 * l) - 1 ≤ (exp 2 - 3) * σ ^ 2 := by
    have he := exp_le_exp.mpr (show u₂ - 2 * l ≤ u₂ by linarith)
    linarith [congrArg (fun a ↦ a * σ ^ 2) hphi]
  have hr := sqrt_le_sqrt hh
  rw [sqrt_mul' _ (sq_nonneg σ), sqrt_sq hσ] at hr
  exact (mul_le_mul_of_nonneg_left
    (hr.trans (mul_le_mul_of_nonneg_right spread_coeff hσ)) hs).trans_eq (by ring)

/-- Theorem 12(a.i), Eq. (23). The two first-order error terms together cost at most `0.5345 s θ²`. -/
theorem first_cost {l u s θ g B : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u)
    (hw : u - l ≤ 2 * (sinh θ - θ)) (hs : 0 ≤ s) (ht : 0 ≤ θ) (h1 : θ ≤ 1)
    (hg : 0 ≤ g) (hgt : g ≤ s * θ) (hb : B ≤ 0.7183 * θ ^ 2) :
    (exp (-l) - exp (-u)) / 2 * g + s * exp (-l) * B / 2 ≤ 0.5345 * s * θ ^ 2 := by
  have he := exp_le_one_iff.mpr (neg_nonpos.mpr hl)
  have hgap := (inverse_gap hl hlu).trans (hw.trans (cubic ht h1))
  have hpow := pow_le_pow_of_le_one ht h1 (show 2 ≤ 4 by norm_num)
  calc
    _ ≤ 0.3505 * θ ^ 3 / 2 * (s * θ) + s * (0.7183 * θ ^ 2) / 2 := by
      apply add_le_add
      · exact mul_le_mul (by linarith) hgt hg (by positivity)
      · have he' := mul_le_of_le_one_right hs he
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ s * exp (-l))
          |>.trans (mul_le_mul_of_nonneg_right he' (by positivity))) (by norm_num)
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hpow hs, mul_nonneg hs (sq_nonneg θ)]

end CertifiedAttention.Node
