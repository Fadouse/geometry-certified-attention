module

public import CertifiedAttention.RandomUpper

/-!
# Matching fixed-confidence probe rates

The input grid may have any number of extra zero coordinates. Both
classes use the same vector oracle, with a uniform budget over queries,
input values and random seeds.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Random
open Finset Real Program Oracle Resolution Adaptive RegularGrid Padding CertifiedAttention.Lattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d g r p n z : ℕ} {L M R β c C ε δ : ℝ}

omit [InnerProductSpace ℝ E] in
theorem simulate_law {Q A B X : Type*} {V : X → Prop} {o : X → Q → A}
    {o' : X → Q → B} {t t' : X → E} (f : A → B)
    (ho : ∀ x, f ∘ o x = o' x) (ht : t = t')
    (h : possible V o' t' ε δ n) : possible V o t ε δ n := by
  subst t'
  obtain ⟨Ω,m,μ,hp,D,ok⟩ := h
  refine ⟨Ω,m,μ,hp,fun z ↦ simulate (fun _ ↦ f) id (D z),fun x hx ↦ ?_⟩
  have hs (z) := simulation (fun _ ↦ f) id (D z) (o x)
  have he : (fun i ↦ f (o x i)) = o' x := ho x
  simp only [he,id_eq] at hs
  simp only [succeeds,fun z ↦ (hs z).1,fun z ↦ (hs z).2]
  exact ok x hx

def costs (z : ℕ) (V : (Rows d g → E) → Prop) (r : ℕ) (R β ε δ : ℝ) : Set ℕ :=
  {n | ∀ q : Ambient.Query d z, R * ‖q‖ = β →
    possible V (Ambient.data z r R) (Ambient.targetValue R q) ε δ n}

theorem project (V : (Rows d g → E) → Prop) (h : n ∈ costs z V r R β ε δ) :
    n ∈ budgets V r R β ε δ := by
  intro q hq
  exact simulate_law (inflate (Fin z)) (fun v ↦ (Ambient.data_expand z r R v).symm)
    (funext fun v ↦ (Ambient.target_proj (vector (Fin z) q) v).symm)
    (h _ (by rwa [vector_norm]))

theorem attainable (W : (g : ℕ) → (Rows d g → E) → Prop) (z : ℕ)
    (hd : 0 < d) (hr : 0 ≤ R) (hδ : 0 < δ) (he : 0 < ε) (he' : ε ≤ 1)
    (hw : Uniform W r p R β C) (G : ℕ) :
    ⌊upper d p C δ * target d (2*p+d) ((2^G)^d) (ε^2)⌋₊ ∈
      costs z (W (2^G)) r R β ε δ := by
  intro q hq
  refine simulate_law compress ?_ (funext fun v ↦ Ambient.target_proj q v)
    (achieve W hd hr hδ he he' hw G (restrict q)
      ((mul_le_mul_of_nonneg_left (restrict_le q) hr).trans_eq hq))
  intro v
  funext i
  rw [Function.comp_apply, Ambient.data_expand,Function.comp_apply,Padding.inverse]

def rate (d p n : ℕ) (ε : ℝ) :=
  min (n : ℝ) (ε⁻¹ ^ ((2:ℝ)*d/(2*p+d : ℕ)))

theorem as_target (d p n : ℕ) (he : 0 < ε) :
    rate d p n ε = target d (2*p+d) n (ε^2) := by
  rw [rate,target,← inv_pow,← Real.rpow_natCast_mul (by positivity)]
  push_cast
  rw [mul_div_assoc]

def Theta (z : ℕ) (W : (g : ℕ) → (Rows d g → E) → Prop) (r p : ℕ) (R β δ : ℝ) :=
  ∃ k K ε₀ : ℝ, 0 < k ∧ 0 < K ∧ 0 < ε₀ ∧ ∀ (G : ℕ) (ε : ℝ), 0 < ε → ε < ε₀ →
    let S := costs z (W (2^G)) r R β ε δ
    let f := rate d p ((2^G)^d) ε
    let N := sInf S
    N ∈ S ∧ k*f ≤ (N:ℝ) ∧ (N:ℝ) ≤ K*f

theorem matching (V : Lower.Class d) (W : (g : ℕ) → (Rows (d+1) g → E) → Prop)
    (z : ℕ) (hc : 0 < c) (hr : 0 < R) (hb : 0 < β) (hm : 0 < M)
    (hδ : 0 < δ) (hd : δ < 1/2)
    (hconst : ∀ g, V g (fun _ ↦ M) ∧ V g (fun _ ↦ -M))
    (hh : Lower.Hard V r p c R β) (u : E) (hu : ‖u‖ = 1)
    (hw : ∀ g v, V g v → W g (embed u v)) (hU : Uniform W r p R β C) :
    Theta z W r p R β δ := by
  refine ⟨_,_,min 1 (min M (c/8)),
    div_pos (Lower.constant_pos (d+1) (r+1) (2*p+(d+1)) (show 0 < c^2/32 by positivity) hb) (reps hd).1,
    upper_pos (d+1) p C δ, by positivity, ?_⟩
  intro G ε he hε
  obtain ⟨he₁,hε'⟩ := lt_min_iff.mp hε
  obtain ⟨heM,hec⟩ := lt_min_iff.mp hε'
  have ha := attainable W z (Nat.succ_pos d) hr.le hδ he he₁.le hU G
  have hn := Nat.sInf_mem (Set.nonempty_of_mem ha)
  dsimp only
  rw [as_target _ _ _ he]
  refine ⟨hn,?_,?_⟩
  · rw [div_mul_eq_mul_div,div_le_iff₀ (reps hd).1,mul_comm _ (repetitions δ:ℝ)]
    exact lower_bound V hc hr hb hconst hh he heM hec.le u hu hd _ (hw _) (project _ hn)
  exact (Nat.cast_le.mpr (Nat.sInf_le ha)).trans (Nat.floor_le
    (mul_nonneg (upper_pos _ _ _ _).le (by unfold target; positivity)))

theorem bounded (z d r : ℕ) (hm : 0 < M) (hr : 0 < R) (hb : 0 < β)
    (hδ : 0 < δ) (hd : δ < 1/2) (u : E) (hu : ‖u‖ = 1) :
    Theta (d:=d+1) (E:=E) z (fun _ ↦ Game.bounded M) r (r+1) R β δ := by
  refine matching _ _ z (mul_pos hm (Strips.coefficient_pos (r+1) hb)) hr hb hm hδ hd ?_
    (Lower.bounded_hard d r R hm hb) u hu ?_ (uniform_bounded E _ _ hm.le hb.le)
  · intro g; simp [Lower.bounded,abs_of_pos hm]
  · intro g v hv i; rw [embed_norm u hu]; exact hv i

theorem lipschitz (z d r : ℕ) (hm : 0 < M) (hl : 0 < L) (hr : 0 < R) (hb : 0 < β)
    (hδ : 0 < δ) (hd : δ < 1/2) (u : E) (hu : ‖u‖ = 1) :
    Theta (d:=d+1) (E:=E) z (fun _ ↦ Game.smooth M L R) r (r+2) R β δ := by
  refine matching _ _ z (Strips.smoothConst_pos d (r+1) hm hl hr hb) hr hb hm hδ hd ?_
    (Lower.smooth_hard d r hm hl hr hb) u hu ?_
    (uniform_lipschitz E _ _ hm.le hl.le hr.le hb.le)
  · intro g
    have h (x y : Rows (d+1) g) : 0 ≤ L * Strips.distance (key R x) (key R y) :=
      mul_nonneg hl.le (sqrt_nonneg _)
    simp [Lower.smooth,Lower.bounded,abs_of_pos hm,h]
  · intro g v hv
    refine ⟨fun i ↦ (embed_norm u hu v i).le.trans (hv.1 i), ?_⟩
    intro i j
    rw [embed_distance u hu,point_dist]
    exact hv.2 i j

end CertifiedAttention.Random
