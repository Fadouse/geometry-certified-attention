module

public import CertifiedAttention.Amplify
public import CertifiedAttention.Ambient

/-!
# Randomized minimax budgets on the cyclic grid

The worst-case budget is uniform over seeds. Each input separately has
a failure indicator of integral at most δ. The seed space and law can
depend on the public query. No independence of successive probes is assumed.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Random
open Finset Real Adaptive Oracle Program MeasureTheory Resolution RegularGrid
open CertifiedAttention.Lattice

variable {E X Q A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d g G r p n : ℕ} {ε δ R M β c : ℝ}

def possible (V : X → Prop) (o : X → Q → A) (target : X → E) (ε δ : ℝ) (n : ℕ) :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ ∧
  ∃ D : Ω → Strategy Q A E, ∀ x, V x → succeeds μ D (o x) (target x) ε δ n

def budgets (V : (Rows d g → E) → Prop) (r : ℕ) (R β ε δ : ℝ) : Set ℕ :=
  {n | ∀ q : Game.Query d, R * ‖q‖ = β →
    possible V (Game.data r R) (Game.targetValue R q) ε δ n}

omit [InnerProductSpace ℝ E] in
theorem one_probe {V : X → Prop} {o : X → Q → A} {t : X → E}
    (h : possible V o t ε δ n) (hd : δ < 1/2) {v w : X} (hv : V v) (hw : V w)
    (gap : 2*ε < ‖t v - t w‖) : 1 ≤ n := by
  obtain ⟨Ω,m,μ,hp,D,ok⟩ := h
  by_contra! hn
  let f (x : X) (z : Ω) := miss ε ‖t x - run (o x) (D z)‖
  have hsum (z : Ω) : 1 ≤ f v z + f w z := by
    have hcost := (ok v hv).1 z
    unfold f
    cases he : D z with
    | ask q s => rw [he,cost,queries,List.length_cons] at hcost; omega
    | stop a =>
      simp only [run,miss]
      have h := norm_sub_le (t v-a) (t w-a)
      rw [sub_sub_sub_cancel_right] at h
      by_cases hv : ε < ‖t v - a‖ <;> by_cases hw : ε < ‖t w - a‖ <;> simp [hv,hw]
      linarith
  have h₁ : Integrable (f v) μ := (ok v hv).2.1
  have h₂ : Integrable (f w) μ := (ok w hw).2.1
  have hi := integral_mono (integrable_const (μ:=μ) (1:ℝ)) (h₁.add h₂) hsum
  rw [integral_const,probReal_univ,one_smul] at hi
  change 1 ≤ ∫ x, f v x + f w x ∂μ at hi
  rw [integral_add h₁ h₂] at hi
  exact (not_le.mpr (by linarith : δ+δ < 1)) (hi.trans (add_le_add (ok v hv).2.2 (ok w hw).2.2))

theorem scale_test (t d p : ℕ) (hc : 0 < c) {H : ℝ} (hH : c * scale t ^ p ≤ H)
    (ht : 2*ε^2 ≤ c^2/8 * scale t ^ (2*p+d)) :
    16*(Fintype.card (Rows d (2^t)):ℝ)*ε^2 ≤ H^2 := by
  have hp := scale_pos t
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hH 2)
  simp only [Rows,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  rw [pow_add,Nat.mul_comm 2 p, pow_mul] at ht
  rw [mul_pow]
  have hi : scale t ^ d * ((2:ℝ)^t)^d = 1 := by
    rw [← mul_pow,scale,inv_mul_cancel₀ (by positivity),one_pow]
  have ha := mul_le_mul_of_nonneg_right ht (show 0 ≤ ((2:ℝ)^t)^d by positivity)
  rw [mul_assoc (c^2/8),mul_assoc ((scale t^p)^2),hi] at ha
  linarith

theorem hard_level (V : Lower.Class d) (hc : 0 < c)
    (hr : 0 < R) (hb : 0 < β) (hh : Lower.Hard V r p c R β)
    (u : E) (hu : ‖u‖ = 1) (he : 0 < ε) (hd : δ < 1/2)
    (W : (Rows (d+1) g → E) → Prop) (hw : ∀ v, V g v → W (embed u v))
    (hn : n ∈ budgets W r R β ε δ)
    (t m : ℕ) [NeZero m] (hm : ∃ i, m = 2^i) (hg : g = 2^t*(2^(r+1)*m))
    (ht : 2*ε^2 ≤ c^2/32 * scale t ^ (2*p+(d+1))) :
    Peak.ψ β / 2 * (2:ℝ)^(t*(d+1)) ≤ (repetitions δ:ℝ)*n := by
  subst g
  obtain ⟨Ω,meas,μ,hp,D,ok⟩ := hn (Game.axis d R β) (Game.axis_norm d hr hb)
  obtain ⟨f,H,hv,hs,hH,hadm⟩ := hh t m
  let e := Strips.enum d (r+1) (2^t) m
  let node := fun i : RegularGrid.Node (d+1) (2^t*(2^(r+1)*m)) ↦ i.val
  obtain ⟨mark,locality'⟩ := locality e f (key R) r hv node
    (fun i ↦ Strips.tree hm (box_cyclic i))
  let o := fun w ↦ Game.data r R (embed u (assign e f w))
  have hl : Local o mark := by
    intro q w w' h
    have he := locality' q w w' h
    simp only [o,Game.data,oracle,lift_read _ _ _ u hu]
    change read _ _ q.val _ = read _ _ q.val _ at he
    rw [he]
  have hcap := cap e (Strips.score β) (Peak.pos hb) (Peak.axial hb)
  have hcost := amplified_forced μ _ (normalized e (Strips.score β))
    (by have hψ := Peak.pos hb; positivity) hcap o mark hl D u hu he
    (scale_test (ε:=2*ε) t (d+1) p hc hH (by linarith only [ht])) hd (n:=n) (fun w ↦ by
      have h := ok _ (hw _ (hadm w))
      rw [Game.axis_target hr,respond e f _ hs] at h
      exact h)
  refine le_trans (le_of_eq ?_) hcost
  simp only [one_div,Rows,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,pow_mul]
  have hψ := Peak.pos hb
  field_simp

theorem lower_bound (V : Lower.Class d) (hc : 0 < c)
    (hr : 0 < R) (hb : 0 < β)
    (hconst : ∀ g, V g (fun _ ↦ M) ∧ V g (fun _ ↦ -M))
    (hh : Lower.Hard V r p c R β) (he : 0 < ε) (he' : ε < M) (he'' : ε ≤ c/8)
    (u : E) (hu : ‖u‖ = 1) (hd : δ < 1/2)
    (W : (Rows (d+1) (2^G) → E) → Prop) (hw : ∀ v, V (2^G) v → W (embed u v))
    (hn : n ∈ budgets W r R β ε δ) :
    Lower.constant (d+1) (r+1) (2*p+(d+1)) (c^2/32) β *
      target (d+1) (2*p+(d+1)) ((2^G)^(d+1)) (ε^2) ≤ (repetitions δ:ℝ)*n := by
  have hψ := Peak.pos hb
  have h := critical (d+1) (r+1) (2*p+(d+1)) G (by omega)
    (show 0 < c^2/32 by positivity) (show 0 < ε^2 by positivity) (by nlinarith)
  dsimp only [Lower.constant]
  rw [mul_assoc]
  rcases h with h | ⟨t,ht,hc',hw'⟩
  · have hk := one_probe (hn _ (Game.axis_norm d hr hb)) hd
      (hw _ (hconst _).1) (hw _ (hconst _).2) (by
        rw [Game.axis_target hr,Game.axis_target hr,Lower.dense_const,Lower.dense_const,
          ← sub_smul,norm_smul,Real.norm_eq_abs,hu,mul_one]
        linarith [le_abs_self (M - -M)])
    refine (mul_le_of_le_one_right (by positivity) h).trans ?_
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hk
    have hrep : 1 ≤ repetitions δ := Nat.one_le_iff_ne_zero.mpr
      (by exact_mod_cast (reps hd).1.ne')
    have hr' : (1:ℝ) ≤ repetitions δ := by exact_mod_cast hrep
    linarith [Peak.le_one hb,one_le_mul_of_one_le_of_one_le hr' hn']
  · let m := 2^(G-(r+1+t))
    have hm : NeZero m := ⟨by unfold m;positivity⟩
    refine (mul_le_mul_of_nonneg_left hw' (by positivity)).trans
      (hard_level V hc hr hb hh u hu he hd W hw hn t m ⟨_,rfl⟩ ?_ hc')
    unfold m
    rw [← pow_add,← pow_add,show t+(r+1+(G-(r+1+t)))=G by omega]

end CertifiedAttention.Random
