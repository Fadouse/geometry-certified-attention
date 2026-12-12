module

public import CertifiedAttention.Grid

/-!
# Product-lattice corollary to Theorem 12 · Eq. (31a)

An axis with `m` grid points has centred coordinates `2i + 1 − m`. Its log moment
generating function is a difference of two log-sinh terms. We compare a single
increasing function at `|x|` and `m |x|`, so no differentiation at zero is needed.
-/

@[expose] public section
noncomputable section
namespace CertifiedAttention.Grid
open Finset Real Node

/-- Corollary to Theorem 12, Eq. (31a). The first auxiliary function is zero at the
origin and has derivative `y sinh y` on the positive half-line. -/
theorem sinh_slope_pos {y : ℝ} (hy : 0 < y) : 0 < y * cosh y - sinh y := by
  have h : StrictMonoOn (fun x : ℝ ↦ x * cosh x - sinh x) (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (by fun_prop)
    intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    have hd : HasDerivAt (fun z ↦ z * cosh z - sinh z) (x * sinh x) x := by
      convert ((hasDerivAt_id' x).mul (hasDerivAt_cosh x)).sub (hasDerivAt_sinh x) using 1
      ring
    rw [hd.deriv]
    exact mul_pos hx (sinh_pos_iff.mpr hx)
  simpa using h (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hy.le hy

/-- Corollary to Theorem 12, Eq. (31a). The numerator of the gap derivative is positive. -/
theorem sinh_gap_pos {y : ℝ} (hy : 0 < y) :
    0 < (3 + y ^ 2) * sinh y - 3 * (y * cosh y) := by
  let D := fun x : ℝ ↦ (3 + x ^ 2) * sinh x - 3 * (x * cosh x)
  have h : StrictMonoOn D (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (by unfold D; fun_prop)
    intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    have hd : HasDerivAt D (x * (x * cosh x - sinh x)) x := by
      unfold D
      convert ((((hasDerivAt_id' x).pow 2).const_add 3).mul (hasDerivAt_sinh x)).sub
        (((hasDerivAt_id' x).mul (hasDerivAt_cosh x)).const_mul 3) using 1
      simp only [Pi.pow_apply]
      ring
    rw [hd.deriv]
    exact mul_pos hx (sinh_slope_pos hx)
  simpa [D] using h (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hy.le hy

/-- `y²/6 − log (sinh y / y)` on the open positive half-line. -/
def sinhGap (y : ℝ) := y ^ 2 / 6 + log y - log (sinh y)

/-- Corollary to Theorem 12, Eq. (31a). Monotonicity of the Gaussian log-MGF gap. -/
theorem sinh_gap_increasing : StrictMonoOn sinhGap (Set.Ioi 0) := by
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt sinhGap
      (((3 + x ^ 2) * sinh x - 3 * (x * cosh x)) / (3 * x * sinh x)) x := by
    have hs := sinh_pos_iff.mpr hx
    unfold sinhGap
    convert ((((hasDerivAt_id' x).pow 2).div_const 6).add (hasDerivAt_log hx.ne')).sub
      ((hasDerivAt_sinh x).log hs.ne') using 1
    field_simp
    ring
  apply strictMonoOn_of_deriv_pos (convex_Ioi _) (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
  intro x hx
  rw [interior_Ioi, Set.mem_Ioi] at hx
  rw [(hd x hx).deriv]
  exact div_pos (sinh_gap_pos hx) (mul_pos (by positivity) (sinh_pos_iff.mpr hx))

/-- The log ratio is zero when the score along this axis is constant. -/
def logRatio (m x : ℝ) := if x = 0 then 0 else log (sinh (m * x) / (m * sinh x))

/-- Corollary to Theorem 12, Eq. (31a). The one-axis analytic inequality holds for
all real dilations `m ≥ 1`, including `m = 1`, and for either sign of `x`. -/
theorem logRatio_le {m : ℝ} (hm : 1 ≤ m) (x : ℝ) :
    logRatio m x ≤ (m ^ 2 - 1) * x ^ 2 / 6 := by
  have hm' : 0 < m := by linarith
  have bound (y : ℝ) (hy : 0 < y) :
      log (sinh (m * y) / (m * sinh y)) ≤ (m ^ 2 - 1) * y ^ 2 / 6 := by
    have h := sinh_gap_increasing.monotoneOn hy (mul_pos hm' hy) (le_mul_of_one_le_left hy.le hm)
    unfold sinhGap at h
    rw [log_mul hm'.ne' hy.ne'] at h
    have hs := sinh_pos_iff.mpr hy
    rw [log_div (sinh_ne_zero.mpr (mul_pos hm' hy).ne') (mul_pos hm' hs).ne',
      log_mul hm'.ne' hs.ne']
    linarith
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [logRatio, ite_eq_right hx.ne]
    simpa only [mul_neg, sinh_neg, neg_div_neg_eq, neg_sq] using bound (-x) (neg_pos.mpr hx)
  · simp [hx, logRatio]
  · rw [logRatio, ite_eq_right hx.ne']
    exact bound x hx

/-- Corollary to Theorem 12, Eq. (31a). Multiply the finite exponential sum by `sinh x`
to telescope it; this identity holds even at `x = 0`. -/
theorem uniform_telescope (m : ℕ) (x : ℝ) :
    (∑ i : Fin m, exp (x * coord i)) * sinh x = sinh (m * x) := by
  let w (k : ℕ) := exp (x * (2 * (k : ℝ) + 1 - m))
  let F (k : ℕ) := exp ((2 * (k : ℝ) - m) * x) / 2
  have step (k : ℕ) : w k * sinh x = F (k + 1) - F k := by
    unfold w F
    rw [sinh_eq, ← mul_div_assoc, mul_sub, ← exp_add, ← exp_add]
    push_cast
    ring_nf
  change (∑ i : Fin m, w i.val) * sinh x = _
  rw [Fin.sum_univ_eq_sum_range w, sum_mul]
  simp only [step, sum_range_sub]
  unfold F
  rw [sinh_eq]
  push_cast
  ring_nf

/-- Corollary to Theorem 12, Eq. (31a). Normalized discrete-uniform CGF, with the
zero-argument value proved from the sum rather than a formal `0/0`. -/
theorem uniform_cgf (m : ℕ) [NeZero m] (x : ℝ) :
    kappa (fun i : Fin m ↦ x * coord i) = logRatio m x := by
  by_cases hx : x = 0
  · unfold kappa boltz
    simp [hx, avg_const, logRatio]
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hs := sinh_ne_zero.mpr hx
  rw [kappa, avg, Fintype.card_fin, logRatio, ite_eq_right hx, ← uniform_telescope]
  unfold boltz
  congr 1
  field_simp

/-- Corollary to Theorem 12, Eq. (31a). The variance proxy in one dimension is the
actual variance: `coord_variance` gives `(m² − 1)/3`. -/
theorem uniform_subgaussian (m : ℕ) [NeZero m] (x : ℝ) :
    log ((∑ i : Fin m, exp (x * coord i)) / m) ≤ ((m : ℝ) ^ 2 - 1) * x ^ 2 / 6 := by
  have hm : 1 ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  simpa only [kappa, avg, boltz, Fintype.card_fin] using
    (uniform_cgf m x).le.trans (logRatio_le hm x)

variable {d : ℕ}

/-- Corollary to Theorem 12, Eq. (31a). Factor the product-grid MGF into uniform
one-dimensional MGFs. -/
theorem product_mgf (m : ℕ) (q : Fin d → ℝ) :
    avg (boltz (score (a := m) q)) =
      ∏ j, avg (boltz (fun i : Fin m ↦ q j * coord i)) := by
  have h := Fintype.prod_sum (κ := fun _ : Fin d ↦ Fin m) (fun j i ↦ exp (q j * coord i))
  simp only [avg, boltz, score, exp_sum, prod_div_distrib, h, prod_const, card_univ,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

/-- Corollary to Theorem 12, Eq. (31a). Evaluating one log ratio per axis gives the
exact centred log partition function of the cube. -/
theorem product_cgf (m : ℕ) [NeZero m] (q : Fin d → ℝ) :
    kappa (score (a := m) q) = ∑ j, logRatio m (q j) := by
  rw [kappa, product_mgf, log_prod (fun j _ ↦ (boltz_pos _).ne')]
  exact sum_congr rfl fun j _ ↦ uniform_cgf m (q j)

/-- Corollary to Theorem 12, Eq. (31a). The product CGF is bounded by half the exact
score variance, with no factor depending on the number of axes. -/
theorem product_subgaussian (m : ℕ) [NeZero m] (q : Fin d → ℝ) :
    kappa (score (a := m) q) ≤ rms (score (a := m) q) ^ 2 / 2 := by
  have hm : 1 ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  rw [product_cgf, rms_sq, score_variance]
  refine (sum_le_sum fun j _ ↦ logRatio_le hm (q j)).trans_eq ?_
  rw [← sum_div, ← mul_sum]; ring

end CertifiedAttention.Grid
