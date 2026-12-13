module

public import CertifiedAttention.PriceUpper

/-!
# A two-resolution witness in each value class

Pass from the scalar construction to any unit output direction. The
universal budget excludes the case where no oracle question can be asked.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Price
open Finset Real Oracle Hidden Strips Adaptive Program RegularGrid Resolution
open CertifiedAttention.Lattice CertifiedAttention.Random

variable {d r g a s m : ℕ} {R L β price M ε δ W : ℝ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def signal (d s a : ℕ) (M L R β : ℝ) :=
  if a=0 then M * coefficient s β else smoothConst d s M L R β

theorem positive (d s a : ℕ) (hm : 0 < M) (hl : 0 < L) (hr : 0 < R) (hb : 0 < β) :
    0 < signal d s a M L R β := by
  unfold signal
  split
  · exact mul_pos hm (coefficient_pos _ hb)
  · exact smoothConst_pos _ _ hm hl hr hb

theorem witness (d s t k m : ℕ) [NeZero m] (ha : a ≤ 1)
    (hm : 0 < M) (hl : 0 < L) (hr : 0 < R) (hb : 0 < β) (u : E) (hu : ‖u‖ = 1) :
    let e := Boxes.grid d s (2^t) (2^k) m
    ∃ (A : ℝ) (f : Rest d s m → ℝ) (H : ℝ),
      Signal e (pattern A f) (score β) H ∧
      signal d s a M L R β * scale t ^ s * scale (t+k)^a ≤ H ∧
      ∀ w, Price.values a M L R (embed u (assign e (pattern A f) w)) := by
  by_cases h : a=0
  · subst a
    obtain ⟨H,hS,hH⟩ := Boxes.bounded_height hb hm d s t k m
    refine ⟨M,fun _ ↦ 1,H,hS,by simpa [signal] using hH,fun w ↦ ?_⟩
    rw [Price.values,ite_eq_left rfl]
    intro x
    rw [embed_norm _ hu]
    exact Boxes.bound hm.le le_rfl _ (by simp) _ _
  · have h₁ : a=1 := by omega
    subst a
    obtain ⟨H,hS,hH⟩ := Boxes.smooth_height hb hm hl hr d s t k m
    refine ⟨_,_,H,hS,by simpa [signal] using hH,fun w ↦ ?_⟩
    rw [Price.values,ite_eq_right (by decide : (1:ℕ) ≠ 0)]
    refine ⟨fun x ↦ ?_,fun i j ↦ ?_⟩
    · rw [embed_norm _ hu]
      exact Boxes.bound (smooth_nonneg hm.le hl.le hr.le) (min_le_left _ _) mask mask_le _ _
    · rw [embed_distance _ hu,point_dist]
      exact Boxes.lipschitz hm.le hl.le hr w i j

theorem count_le {Q A Y : Type*} (fee : Q → ℝ) (hf : ∀ i, 1 ≤ fee i) (o : Q → A)
    (D : Strategy Q A Y) : (cost o D:ℝ) ≤ spend fee o D := by
  unfold cost spend
  induction queries o D with
  | nil => simp
  | cons i l ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.cast_succ]
    linarith [hf i]

omit [InnerProductSpace ℝ E] in
theorem necessary {X Q A : Type*} {V : X → Prop} {z : X → E} {fee : Q → ℝ}
    {o : X → Q → A} {rand : Bool} (h : attainable rand o fee V z ε δ W)
    (hf : ∀ i, 1 ≤ fee i) (hd : δ < 1/2) {x y : X} (hx : V x) (hy : V y)
    (hz : 2*ε < ‖z x-z y‖) : 1 ≤ W := by
  by_contra! hW
  have hz' (D : Strategy Q A E) (u : X) (hc : spend fee (o u) D ≤ W) : cost (o u) D ≤ 0 := by
    have hh := ((count_le fee hf _ _).trans hc).trans_lt hW
    have hlow : cost (o u) D < 1 := by exact_mod_cast hh
    omega
  cases rand with
  | false =>
    obtain ⟨D,hD⟩ := h
    have h₁ := (hD x hx).2
    have h₂ := (hD y hy).2
    have hq := hz' D x (hD x hx).1
    cases D with
    | stop c =>
      have h := (norm_sub_le _ _).trans (add_le_add h₁ h₂)
      rw [run,run,sub_sub_sub_cancel_right] at h
      linarith
    | ask q k => simp [cost,queries] at hq
  | true =>
    obtain ⟨Ω,m,μ,hμ,D,hD⟩ := h
    have hh : possible V o z ε δ 0 :=
      ⟨Ω,m,μ,hμ,D,fun u hu ↦ ⟨fun i ↦ hz' _ _ ((hD u hu).1 i),(hD u hu).2⟩⟩
    exact (by decide : ¬1 ≤ (0:ℕ)) (one_probe hh hd hx hy hz)

def feasible (rand : Bool) (r a : ℕ) (price M L R β ε δ W : ℝ) (d g : ℕ) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  attainable rand (Game.data r R) (fee price) (Price.values (E:=E) (g:=g) a M L R)
    (Game.targetValue R (Game.axis d R β)) ε δ W

theorem one [NeZero g] (u : E) (hu : ‖u‖ = 1) {rand : Bool}
    (hp : 1 ≤ price) (hm : 0 < M) (hl : 0 < L) (hr : 0 < R)
    (hd : δ < 1/2) (he : ε < M) (h : feasible rand r a price M L R β ε δ W d g E) :
    1 ≤ W := by
  let v (c : ℝ) := embed u (fun _ : Rows (d+1) g ↦ c)
  have hv (c : ℝ) (hc : |c| ≤ M) : Price.values a M L R (v c) := by
    have h₁ : Game.bounded M (v c) := fun i ↦ (embed_norm u hu _ i).le.trans hc
    unfold Price.values
    split
    · exact h₁
    · refine ⟨h₁,fun i j ↦ ?_⟩
      simp only [v,embed,sub_self,norm_zero]
      positivity
  refine necessary h (fun i ↦ ?_) hd (hv M (by rw [abs_of_pos hm]))
    (hv (-M) (by rw [abs_neg,abs_of_pos hm])) ?_
  · unfold fee Boxes.charge
    split <;> simp [hp]
  · unfold v
    rw [Game.axis_target hr,Game.axis_target hr,Lower.dense_const,Lower.dense_const,
      ← sub_smul,norm_smul,Real.norm_eq_abs,hu,mul_one]
    linarith [le_abs_self (M - -M)]

end CertifiedAttention.Price
