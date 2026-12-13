module

public import CertifiedAttention.Median

/-!
# Exact symmetric-block minimax risk (Corollary 4)

Central symmetry is represented by a permutation of the rows. Fixed points
at zero and repetitions are allowed. The observation matrix may contain
any features with constant pair sums, provided it spans 1 and X.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Symmetric
open Finset Real Recovery

variable {T D E S : Type*} [Fintype T] [Fintype D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : T → ℝ) (σ : T ≃ T) (F : D → T → ℝ)

def mass := ∑ i, exp (x i)
def prob (i : T) := exp (x i) / mass x
def deviation (m : ℝ) := ∑ i, |cosh (x i) - cosh m|
def risk (m : ℝ) := deviation x m / ∑ i, cosh (x i)

theorem shift (c : ℝ) : prob (fun i ↦ c + x i) = prob x := by
  funext i
  simp only [prob, mass, exp_add, ← mul_sum]
  rw [mul_div_mul_left _ _ (exp_pos c).ne']

theorem reflect_sum (h : ∀ i, x (σ i) = -x i) (f : ℝ → ℝ) :
    ∑ i, (f (x i) + f (-x i)) = 2 * ∑ i, f (x i) := by
  simp only [← h, sum_add_distrib, σ.sum_comp (fun i ↦ f (x i)), two_mul]

theorem even_mass (h : ∀ i, x (σ i) = -x i) : mass x = ∑ i, cosh (x i) := by
  unfold mass
  simp only [cosh_eq, ← sum_div]
  rw [reflect_sum x σ h exp]
  ring

theorem secant_loss [Nonempty T] (h : ∀ i, x (σ i) = -x i) {m : ℝ} (hm : 0 ≤ m) :
    loss (prob x) (fun i ↦ (cosh m + slopeAt m * x i) / mass x) = risk x m := by
  have hmass : 0 < mass x := sum_pos (fun i _ ↦ exp_pos _) univ_nonempty
  have ha := reflect_sum x σ h (fun t ↦ |err m t|)
  simp only [pair_error hm, ← mul_sum] at ha
  have he : ∑ i, |err m (x i)| = deviation x m := by unfold deviation; linarith
  simp only [loss, prob, ← sub_div, abs_div, abs_of_pos hmass, ← sum_div]
  rw [show (∑ i, |exp (x i) - (cosh m + slopeAt m * x i)|) = deviation x m from he,
    even_mass x σ h, risk]

theorem dual_gain (h : ∀ i, x (σ i) = -x i) (w : ℝ → ℝ) (m : ℝ)
    (hz : ∑ i, w |x i| = 0) (hw : ∀ i,
      w |x i| * (cosh (x i) - cosh m) = |cosh (x i) - cosh m|) :
    gain (prob x) (fun i ↦ w |x i|) = risk x m := by
  have ha := reflect_sum x σ h (fun t ↦ exp t * w |t|)
  simp only [abs_neg, ← add_mul] at ha
  have hb : ∑ i, exp (x i) * w |x i| = deviation x m := by
    simp only [deviation, ← hw, mul_sub, sum_sub_distrib, ← sum_mul, hz, zero_mul,
      sub_zero]
    simp only [cosh_eq, div_mul_eq_mul_div, ← sum_div, mul_comm (w _)]
    linarith
  simp only [gain, prob, div_mul_eq_mul_div, ← sum_div]
  rw [hb, even_mass x σ h, risk]

omit [Fintype D] in
theorem even_feasible (h : ∀ i, x (σ i) = -x i)
    (hf : ∀ j, ∃ c, ∀ i, F j i + F j (σ i) = c)
    (w : ℝ → ℝ) (hw : ∀ a, |w a| ≤ 1) (hz : ∑ i, w |x i| = 0) :
    feasible F (fun i ↦ w |x i|) := by
  refine ⟨fun i ↦ hw _, fun j ↦ ?_⟩
  obtain ⟨c,hc⟩ := hf j
  have ha := σ.sum_comp (fun i ↦ F j i * w |x i|)
  simp only [h, abs_neg] at ha
  have hb : (∑ i, F j i * w |x i|) + ∑ i, F j (σ i) * w |x i| = 0 := by
    simp only [← sum_add_distrib, ← add_mul, hc, ← mul_sum, hz, mul_zero]
  unfold gain
  linarith

theorem secant_fit (a b : D → ℝ) (ha : ∀ i, fit F a i = 1) (hb : ∀ i, fit F b i = x i)
    (m : ℝ) : ∃ c, fit F c = fun i ↦ (cosh m + slopeAt m * x i) / mass x := by
  refine ⟨fun j ↦ (cosh m * a j + slopeAt m * b j) / mass x, ?_⟩
  funext i
  simp only [fit, div_mul_eq_mul_div, ← sum_div, add_mul, mul_assoc, sum_add_distrib,
    ← mul_sum]
  change (cosh m * fit F a i + slopeAt m * fit F b i) / mass x = _
  rw [ha, hb, mul_one]

theorem symmetric_minimax [Nonempty T] (h : ∀ i, x (σ i) = -x i)
    (hf : ∀ j, ∃ c, ∀ i, F j i + F j (σ i) = c)
    (a b : D → ℝ) (ha : ∀ i, fit F a i = 1) (hb : ∀ i, fit F b i = x i)
    (side : (T → E) → S) (even : ∀ v, side (-v) = side v)
    {M m : ℝ} (hM : 0 ≤ M) (e : E) (he : ‖e‖ = 1) (hm : Median x m) :
    IsLeast (risks F (prob x) side M) (M * risk x m) := by
  obtain ⟨w,hw,hz,hw'⟩ := witness x hm
  obtain ⟨c,hc⟩ := secant_fit x F a b ha hb m
  have hl : loss (prob x) (fit F c) = risk x m := by rw [hc, secant_loss x σ h hm.1]
  have hg := dual_gain x σ h w m hz hw'
  rw [← hl]
  exact matching _ _ _ hM e he even c _ (even_feasible x σ F h hf w hw hz) (hl.trans hg.symm)

/-- Original, uncentred key columns, including the constant column. -/
def features (k : T → D → ℝ) : Option D → T → ℝ
  | none => fun _ ↦ 1
  | some j => fun i ↦ k i j

def score (k : T → D → ℝ) (q : D → ℝ) (i : T) := ∑ j, q j * k i j

theorem key_minimax [Nonempty T] (k : T → D → ℝ) (q c : D → ℝ)
    (hs : ∀ i j, k i j + k (σ i) j = 2*c j)
    (side : (T → E) → S) (even : ∀ v, side (-v) = side v)
    {M m : ℝ} (hM : 0 ≤ M) (e : E) (he : ‖e‖ = 1)
    (hm : Median (fun i ↦ score k q i - ∑ j, q j * c j) m) :
    IsLeast (risks (features k) (prob (score k q)) side M)
      (M * risk (fun i ↦ score k q i - ∑ j, q j * c j) m) := by
  let y := fun i ↦ score k q i - ∑ j, q j * c j
  have hy : prob (score k q) = prob y := by
    simpa [y] using shift y (∑ j, q j * c j)
  rw [hy]
  apply symmetric_minimax y σ (features k) _ _ (fun j ↦ j.elim 1 (fun _ ↦ 0))
    (fun j ↦ j.elim (-(∑ j, q j * c j)) q) _ _ side even hM e he hm
  · intro i
    have h : score k q i + score k q (σ i) = 2 * ∑ j, q j * c j := by
      rw [score, score, ← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun j _ ↦ by rw [← mul_add, hs]; ring
    unfold y
    linarith
  · rintro (_|j)
    · exact ⟨2,by simp [features]; norm_num⟩
    · exact ⟨2*c j,fun i ↦ hs i j⟩
  · intro i
    simp [fit, Fintype.sum_option, features]
  · intro i
    simp [fit, Fintype.sum_option, features, y, score, sub_eq_add_neg, add_comm]

end CertifiedAttention.Symmetric
