module

public import CertifiedAttention.RandomLower

/-!
# Confidence amplification for a finite family of hard inputs

Select a fixed list of seeds whose empirical failure fractions have
small average squared deviation. This proves the needed deterministic
reduction without placing any measurability assumptions on internal
transcripts or on the choice of a centre of a majority ball.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Random
open Finset Real Adaptive Node MeasureTheory

variable {Ω X Q A E F : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    [Fintype X] [Nonempty X] [NormedAddCommGroup E] {ε δ : ℝ} {m n : ℕ}

theorem seeds (f : X → Ω → ℝ) (hi : ∀ x, Integrable (f x) μ)
    (hz : ∀ x, ∫ w, f x w ∂μ = 0) (hb : ∀ x w, |f x w| ≤ 1) (m : ℕ) :
    ∃ z : Fin m → Ω, avg (fun x ↦ (∑ j, f x (z j))^2) ≤ 3*m := by
  induction m with
  | zero => exact ⟨Fin.elim0,by simp [avg_const]⟩
  | succ m ih =>
    obtain ⟨z,hz'⟩ := ih
    let g := fun x ↦ ∑ j, f x (z j)
    have ex : ∃ w, avg (fun x ↦ g x * f x w) < 1 := by
      by_contra! h
      have h' := interchange μ (fun x w ↦ g x * f x w)
        (fun x ↦ (hi x).const_mul (g x)) h (δ:=0)
        (fun x ↦ by rw [integral_const_mul,hz,mul_zero])
      norm_num at h'
    obtain ⟨w,hw⟩ := ex
    refine ⟨Fin.cons w z,?_⟩
    have h (x) : (∑ j, f x ((Fin.cons w z : Fin (m+1) → Ω) j))^2 ≤ g x ^ 2 + 2 * (g x * f x w) + 1 := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
      change (f x w + g x)^2 ≤ _
      nlinarith [sq_le_sq.mpr ((hb x w).trans (le_abs_self (1:ℝ)))]
    refine (avg_mono h).trans ?_
    rw [avg_add,avg_add,avg_mul,avg_const,Nat.cast_succ]
    change avg (fun x ↦ g x ^ 2) ≤ _ at hz'
    linarith

def follow (k : E → Strategy Q A F) : Strategy Q A E → Strategy Q A F
  | .stop v => k v
  | .ask q next => .ask q fun a ↦ follow k (next a)

omit [NormedAddCommGroup E] in
theorem run_follow (k : E → Strategy Q A F) (D : Strategy Q A E) (o : Q → A) :
    run o (follow k D) = run o (k (run o D)) ∧
    cost o (follow k D) = cost o D + cost o (k (run o D)) := by
  induction D with
  | stop v => simp [follow,cost,queries,run]
  | ask q next ih =>
    obtain ⟨h,hc⟩ := ih (o q)
    refine ⟨h,?_⟩
    simp only [follow,run,cost,queries,List.length_cons]
    unfold cost at hc
    omega

omit [NormedAddCommGroup E] in
theorem concatenate (D : Fin m → Strategy Q A E) (φ : (Fin m → E) → F) :
    ∃ alg : Strategy Q A F, ∀ o,
      run o alg = φ (fun i ↦ run o (D i)) ∧ cost o alg = ∑ i, cost o (D i) := by
  induction m generalizing F with
  | zero =>
    refine ⟨.stop (φ Fin.elim0),fun o ↦ ?_⟩
    simp only [run,cost,queries,List.length_nil,Finset.univ_eq_empty,sum_empty,and_true]
    exact congrArg φ (Subsingleton.elim _ _)
  | succ m ih =>
    choose k hk using fun y ↦ ih (fun i ↦ D i.succ) (fun v ↦ φ (Fin.cons y v))
    refine ⟨follow k (D 0),fun o ↦ ?_⟩
    obtain ⟨h,hc⟩ := run_follow k (D 0) o
    rw [h,hc,(hk _ o).1,(hk _ o).2,Fin.sum_univ_succ]
    refine ⟨?_,rfl⟩
    congr 1
    funext i
    cases i using Fin.cases <;> simp

def failures (ε : ℝ) (y : Fin m → E) (t : E) :=
  ∑ j, miss ε ‖t-y j‖

open Classical in
def vote (ε : ℝ) (y : Fin m → E) :=
  if h : ∃ t, failures ε y t < m/2 then Classical.choose h else 0

theorem vote_close {t : E} (y : Fin m → E) (ht : failures ε y t < m/2) :
    ‖t - vote ε y‖ ≤ 2*ε := by
  have hv : failures ε y (vote ε y) < m/2 := by
    rw [vote,dite_eq_left (show ∃ t, failures ε y t < m/2 from ⟨_,ht⟩)]
    exact Classical.choose_spec (show ∃ t, failures ε y t < m/2 from ⟨_,ht⟩)
  by_contra! hh
  have h (j) : 1 ≤ miss ε ‖t-y j‖ + miss ε ‖vote ε y-y j‖ := by
    have h := norm_sub_le (t-y j) (vote ε y-y j)
    rw [sub_sub_sub_cancel_right] at h
    by_cases h₁ : ε < ‖t-y j‖ <;> by_cases h₂ : ε < ‖vote ε y-y j‖ <;> simp [miss,h₁,h₂]
    linarith
  have hi := sum_le_sum (s:=univ) (fun i _ ↦ h i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,sum_add_distrib] at hi
  unfold failures at *
  linarith


def repetitions (δ : ℝ) := ⌈32/(1/2-δ)^2⌉₊

theorem reps (hd : δ < 1/2) : 0 < (repetitions δ:ℝ) ∧
    32 ≤ (repetitions δ:ℝ) * (1/2-δ)^2 := by
  have h : 0 < (1/2-δ)^2 := pow_pos (sub_pos.mpr hd) _
  exact ⟨lt_of_lt_of_le (by positivity) (Nat.le_ceil _), (div_le_iff₀ h).mp (Nat.le_ceil _)⟩

theorem amplify (o : X → Q → A) (t : X → E)
    (D : Ω → Strategy Q A E) (hd : δ < 1/2)
    (ok : ∀ x, succeeds μ D (o x) (t x) ε δ n) :
    ∃ alg : Strategy Q A E, (∀ x, cost (o x) alg ≤ repetitions δ * n) ∧
      avg (fun x ↦ miss (2*ε) ‖t x - run (o x) alg‖) < 3/16 := by
  let m := repetitions δ
  let b := fun x z ↦ miss ε ‖t x - run (o x) (D z)‖
  let P := fun x ↦ ∫ z, b x z ∂μ
  let f := fun x z ↦ b x z - P x
  have hi (x) : Integrable (b x) μ := (ok x).2.1
  have hi' (x) : Integrable (f x) μ := (hi x).sub (integrable_const _)
  have hz (x) : ∫ z, f x z ∂μ = 0 := by
    unfold f
    rw [integral_sub (hi x) (integrable_const _),integral_const,probReal_univ,one_smul]
    exact sub_self _
  have ph (x) : P x ≤ δ := (ok x).2.2
  have hb (x z) : |f x z| ≤ 1 := by
    have hp : 0 ≤ P x := integral_nonneg fun _ ↦ miss_nonneg _ _
    unfold f b miss
    split <;> rw [abs_le] <;> constructor <;> linarith [ph x]
  obtain ⟨s,hs⟩ := seeds μ f hi' hz hb m
  obtain ⟨alg,ha⟩ := concatenate (fun i ↦ D (s i)) (vote ε)
  refine ⟨alg,fun x ↦ ?_,?_⟩
  · rw [(ha _).2]
    simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
      sum_le_sum (s:=univ) (fun j _ ↦ (ok x).1 (s j))
  let c := (m:ℝ)*(1/2-δ)
  obtain ⟨hm,hm'⟩ := reps hd
  have hc : 0 < c := mul_pos hm (sub_pos.mpr hd)
  have pointwise (x) : c^2 * miss (2*ε) ‖t x - run (o x) alg‖ ≤ (∑ j, f x (s j))^2 := by
    rw [(ha _).1]
    unfold miss
    split
    next hh =>
      rw [mul_one]
      have ht := not_lt.mp (mt (vote_close (ε:=ε) (t:=t x)
        (fun i ↦ run (o x) (D (s i)))) (not_le.mpr hh))
      change (m:ℝ)/2 ≤ ∑ j, b x (s j) at ht
      apply pow_le_pow_left₀ hc.le _ 2
      unfold f c
      rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      linarith only [ht,mul_le_mul_of_nonneg_left (ph x) (show (0:ℝ) ≤ m by positivity)]
    next => rw [mul_zero]; positivity
  have h := avg_mono pointwise
  rw [avg_mul] at h
  apply lt_of_mul_lt_mul_left _ (sq_nonneg c)
  refine h.trans_lt (hs.trans_lt ?_)
  change 32 ≤ (m:ℝ)*(1/2-δ)^2 at hm'
  change 0 < (m:ℝ) at hm
  unfold c
  nlinarith only [mul_le_mul_of_nonneg_left hm' hm.le,hm]

variable {C Y : Type*} [Fintype C] [Nonempty C] [DecidableEq C]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {κ H : ℝ}

theorem amplified_forced (p : C → ℝ) (hp : ∑ i, p i = 1) (hc : 0 < κ) (cap : ∀ i, p i ≤ κ)
    (o : Input C → Q → A) (mark : Q → C) (hl : Local o mark)
    (D : Ω → Strategy Q A Y) (u : Y) (hu : ‖u‖ = 1)
    (he : 0 < ε) (hs : 16*(Fintype.card C:ℝ)*(2*ε)^2 ≤ H^2) (hd : δ < 1/2)
    (ok : ∀ w, succeeds μ D (o w) (response p H w • u) ε δ n) :
    1 / (2*κ) ≤ (repetitions δ:ℝ)*n := by
  obtain ⟨alg,ha,hb⟩ := amplify μ o _ D hd ok
  by_contra! hn
  have h (w) : (cost (o w) alg:ℝ) < 1/(2*κ) :=
    (show (cost (o w) alg:ℝ) ≤ (repetitions δ:ℝ)*n by exact_mod_cast ha w).trans_lt hn
  exact (not_le.mpr hb) (fixed_run p hp hc cap o mark hl alg h u hu (by positivity) hs)

end CertifiedAttention.Random
