module

public import CertifiedAttention.Resample
public import CertifiedAttention.Mass

/-!
# From unobserved mass to failure probability

Transcript-preserving resampling leaves a sum of independent signs.
Projection onto the hard output line reduces a vector answer to a scalar
with an arbitrary, transcript-dependent offset.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Random
open Finset Real Adaptive Hidden Node MeasureTheory

variable {C Q A E : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ε H κ δ : ℝ}

theorem variation (p : C → ℝ) (U : Finset C) (hp : ∑ i, p i = 1)
    (hu : ∑ i ∈ U, p i ≤ 1/2) (hs : 16*(Fintype.card C:ℝ)*ε^2 ≤ H^2) :
    4*ε^2 ≤ ∑ i ∈ univ \ U, (p i * H)^2 := by
  have hz : 1/2 ≤ ∑ i ∈ univ \ U, p i := by
    linarith [sum_sdiff (f:=p) (subset_univ U)]
  have h := sum_mul_sq_le_sq_mul_sq (univ \ U) (fun _ ↦ (1:ℝ)) (fun i ↦ p i * H)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,← sum_mul,mul_pow] at h
  have hcard : ((univ \ U).card:ℝ) ≤ Fintype.card C := by exact_mod_cast card_le_univ _
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card C:ℝ) by positivity)
  have hsq := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hz 2) (sq_nonneg H)
  have hw := mul_le_mul_of_nonneg_right hcard
    (show 0 ≤ ∑ i ∈ univ \ U, (p i * H)^2 by positivity)
  simp only [mul_pow,← sum_mul] at hw ⊢
  nlinarith only [hs,h,hsq,hw]

omit [Nonempty C] in
theorem split_response (p : C → ℝ) (H z : ℝ) (U : Finset C) (w v : Input C) :
    response p H (replace U w v) - z =
    Signs.signed (fun i ↦ p i * H) ((∑ i ∈ U, p i * (digit (w i) * H)) - z)
      (univ \ U) v := by
  rw [response,← sum_sdiff (subset_univ U),Signs.signed]
  have h₁ : (∑ i ∈ univ \ U, p i * (digit (replace U w v i) * H)) =
      ∑ i ∈ univ \ U, p i * H * digit (v i) := by
    refine sum_congr rfl fun i hi ↦ ?_
    rw [replace,ite_eq_right (mem_sdiff.mp hi).2];ring
  have h₂ : (∑ i ∈ U, p i * (digit (replace U w v i) * H)) =
      ∑ i ∈ U, p i * (digit (w i) * H) := by
    exact sum_congr rfl fun i hi ↦ by rw [replace,ite_eq_left hi]
  rw [h₁,h₂]
  ring

theorem fixed_run (p : C → ℝ) (hp : ∑ i, p i = 1) (hc : 0 < κ) (cap : ∀ i, p i ≤ κ)
    (o : Input C → Q → A) (mark : Q → C) (hl : Local o mark)
    (D : Strategy Q A E) (budget : ∀ w, (cost (o w) D:ℝ) < 1/(2*κ))
    (u : E) (hu : ‖u‖ = 1) (he : 0 < ε) (hs : 16*(Fintype.card C:ℝ)*ε^2 ≤ H^2) :
    3/16 ≤ avg (fun w ↦ miss ε ‖response p H w • u - run (o w) D‖) := by
  rw [resample o mark D hl]
  refine (avg_const (J:=Input C) ((3:ℝ)/16)).symm.le.trans (avg_mono fun w ↦ ?_)
  let U := touched o mark D w
  have hm : ∑ i ∈ U, p i ≤ 1/2 := le_of_not_gt fun h ↦
    (not_le.mpr (budget w)) (probe_count U p hc (fun i _ ↦ cap i) h.le (size o mark D w))
  let z := inner ℝ u (run (o w) D)
  have hb := small_ball (fun i ↦ p i*H) ((∑ i ∈ U, p i * (digit (w i)*H))-z)
    (univ \ U) he (variation p U hp hm hs)
  refine hb.trans (avg_mono fun v ↦ miss_mono _ ?_)
  rw [← split_response, (stable o mark D hl w v).2]
  have h := abs_real_inner_le_norm u (response p H (replace U w v) • u - run (o w) D)
  simpa only [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    hu,one_pow,mul_one,one_mul,z] using h

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Finite averaging over hard inputs, with arbitrary external randomness. -/
theorem interchange {X : Type*} [Fintype X] [Nonempty X] {a : ℝ}
    (f : X → Ω → ℝ) (hi : ∀ x, Integrable (f x) μ)
    (h : ∀ w, a ≤ avg (fun x ↦ f x w)) (hb : ∀ x, ∫ w, f x w ∂μ ≤ δ) :
    a ≤ δ := by
  have ha := integral_mono (integrable_const (μ:=μ) a)
    ((integrable_finsetSum (f:=f) univ (fun x _ ↦ hi x)).div_const (Fintype.card X:ℝ)) h
  rw [integral_const,probReal_univ,one_smul,integral_div,
    integral_finsetSum _ (fun x _ ↦ hi x)] at ha
  exact ha.trans ((avg_mono hb).trans_eq (avg_const _))

/-- A deterministic budget bound that holds for every seed, together with
a per-input failure probability for its estimate. -/
def succeeds {Q A E : Type*} [NormedAddCommGroup E] (D : Ω → Strategy Q A E) (o : Q → A)
    (target : E) (ε δ : ℝ) (n : ℕ) :=
  (∀ w, cost o (D w) ≤ n) ∧
  Integrable (fun w ↦ miss ε ‖target - run o (D w)‖) μ ∧
  ∫ w, miss ε ‖target - run o (D w)‖ ∂μ ≤ δ

theorem random_forced (p : C → ℝ) (hp : ∑ i, p i = 1) (hc : 0 < κ) (cap : ∀ i, p i ≤ κ)
    (o : Input C → Q → A) (mark : Q → C) (hl : Local o mark)
    (D : Ω → Strategy Q A E) {n : ℕ} (u : E) (hu : ‖u‖ = 1)
    (he : 0 < ε) (hs : 16*(Fintype.card C:ℝ)*ε^2 ≤ H^2) (hd : δ < 3/16)
    (ok : ∀ w, succeeds μ D (o w) (response p H w • u) ε δ n) :
    1 / (2*κ) ≤ (n:ℝ) := by
  by_contra! hn
  refine (not_le.mpr hd) (interchange μ (fun w z ↦ miss ε ‖response p H w • u - run (o w) (D z)‖)
    (fun w ↦ (ok w).2.1) (fun z ↦ ?_) (fun w ↦ (ok w).2.2))
  exact fixed_run p hp hc cap o mark hl _ (fun w ↦ (Nat.cast_le.mpr ((ok w).1 z)).trans_lt hn)
    u hu he hs

end CertifiedAttention.Random
