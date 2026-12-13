module

public import CertifiedAttention.GridGame

/-!
# The two-sided minimax rates on cyclic midpoint grids

Both constants and the tolerance threshold are uniform in the side count.
The lower bound uses a line in the output space and the first coordinate
of the input space. The optimal budget is attained.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Game
open Real Finset Adaptive Resolution RegularGrid Program CertifiedAttention.Tree
open CertifiedAttention.Lattice Oracle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {d g r G p n : ℕ} {M L R β ε c : ℝ}

def axis (d : ℕ) (R β : ℝ) : Query (d+1) :=
  WithLp.toLp 2 (fun i ↦ if i = 0 then β/R else 0)

theorem axis_norm (d : ℕ) (hr : 0 < R) (hb : 0 < β) :
    R * ‖axis d R β‖ = β := by
  rw [EuclideanSpace.norm_eq]
  simp only [axis,WithLp.ofLp_toLp,Real.norm_eq_abs,sq_abs,ite_pow]
  simp [sqrt_sq (div_pos hb hr).le]
  field_simp

theorem axis_target (hr : 0 < R) (u : E) (v : Rows (d+1) g → ℝ) :
    targetValue R (axis d R β) (embed u v) = dense (Strips.score β) v • u := by
  have he : (innerSL ℝ (axis d R β) ∘ point R : Rows (d+1) g → ℝ) = Strips.score β := by
    funext i
    rw [Function.comp_apply,query,Readout.affine,zero_add]
    exact Strips.score_query β hr i
  rw [targetValue, he]
  exact Oracle.expand _ _ _

def onLine (r : ℕ) (u : E) (R : ℝ) (q : RegularGrid.Node d g) (a : Reply (Fin d) r) :
    Answer (Fin d) E r := (q.val.card,keySum (key R) r q.val,lift u a)

theorem line (r : ℕ) {u : E} (hu : ‖u‖ = 1) (R : ℝ) (v : Rows (d+1) g → ℝ)
    (alg : Algorithm (d+1) g r E) :
    let plain := simulate (onLine r u R) Result.output alg
    let o := Lower.answers r R (fun i : RegularGrid.Node (d+1) g ↦ i.val) v
    run o plain = (run (data r R (embed u v)) alg).output ∧
    cost o plain = cost (data r R (embed u v)) alg := by
  let o := Lower.answers r R (fun i : RegularGrid.Node (d+1) g ↦ i.val) v
  have h : (fun q ↦ onLine r u R q (o q)) = data r R (embed u v) := by
    funext q
    simp only [data,oracle,lift_read _ _ _ u hu,onLine,o,Lower.answers]
  have he := simulation (onLine r u R) Result.output alg o
  rw [h] at he
  exact he

theorem force (V : Lower.Class d) (hc : 0 < c) (hp : p ≠ 0)
    (hr : 0 < R) (hb : 0 < β)
    (hconst : ∀ g, V g (fun _ ↦ M) ∧ V g (fun _ ↦ -M))
    (hh : Lower.Hard V r p c R β) (hε : 0 < ε) (he : ε < M) (he' : ε ≤ c/2)
    (u : E) (hu : ‖u‖ = 1) (W : (Rows (d+1) (2^G) → E) → Prop)
    (hw : ∀ v, V (2^G) v → W (embed u v)) (hn : n ∈ budgets W r R β ε) :
    Lower.constant (d+1) (r+1) p c β * target (d+1) p ((2^G)^(d+1)) ε ≤ n := by
  obtain ⟨alg,ha⟩ := hn (axis d R β) (axis_norm d hr hb)
  let node := fun i : RegularGrid.Node (d+1) (2^G) ↦ i.val
  let plain := simulate (onLine r u R) Result.output alg
  have ok (v) (hv : V (2^G) v) : Lower.Accurate R β ε u node plain v := by
    obtain ⟨h1,h2,_⟩ := ha _ (hw v hv)
    rw [axis_target hr] at h1
    rw [Lower.Accurate,(line r hu R v alg).1]
    exact h1.trans h2
  obtain ⟨v,hv,h⟩ := Lower.lower V hc hp hb hconst hh (G:=G) rfl hε he he'
    u hu node box_cyclic plain ok
  rw [(line r hu R v alg).2] at h
  exact h.trans (by exact_mod_cast (ha _ (hw v hv)).2.2)

def Theta (W : (g : ℕ) → (Rows d g → E) → Prop) (r p : ℕ) (R β : ℝ) :=
  ∃ k K ε₀ : ℝ, 0 < k ∧ 0 < K ∧ 0 < ε₀ ∧ ∀ (G : ℕ) (ε : ℝ), 0 < ε → ε < ε₀ →
    let N := optimum (W (2^G)) r R β ε
    let f := target d p ((2^G)^d) ε
    N ∈ budgets (W (2^G)) r R β ε ∧ k*f ≤ (N:ℝ) ∧ (N:ℝ) ≤ K*f

theorem two_sided (V : Lower.Class d) (W : (g : ℕ) → (Rows (d+1) g → E) → Prop)
    (hc : 0 < c) (hp : p ≠ 0) (hr : 0 < R) (hb : 0 < β) (hm : 0 < M)
    (hconst : ∀ g, V g (fun _ ↦ M) ∧ V g (fun _ ↦ -M))
    (hh : Lower.Hard V r p c R β) (u : E) (hu : ‖u‖ = 1)
    (hw : ∀ g v, V g v → W g (embed u v)) (C : ℝ)
    (hi : ∀ (G : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 →
      ⌊bound (d+1) (2^G) p C ε⌋₊ ∈ budgets (W (2^G)) r R β ε) :
    Theta W r p R β := by
  have hK : 0 < upperConst (d+1) p 1 C := by unfold upperConst; positivity
  refine ⟨_,_,min 1 (min M (c/2)), Lower.constant_pos (d+1) (r+1) p hc hb,
    hK, by positivity, ?_⟩
  intro G ε hε he
  obtain ⟨h1,h2⟩ := lt_min_iff.mp he
  obtain ⟨heM,hec⟩ := lt_min_iff.mp h2
  have hN := hi G ε hε h1.le
  have hn := Nat.sInf_mem (Set.nonempty_of_mem hN)
  refine ⟨hn, force V hc hp hr hb hconst hh hε heM hec.le u hu _ (hw _) hn, ?_⟩
  exact (Nat.cast_le.mpr (Nat.sInf_le hN)).trans (Nat.floor_le (by
    unfold bound target; positivity))

/-- Theorem 6(ii) for arbitrary bounded vector values. -/
theorem bounded_optimal (d r : ℕ) (hm : 0 < M) (hr : 0 < R) (hb : 0 < β)
    (u : E) (hu : ‖u‖ = 1) :
    Theta (d:=d+1) (E:=E) (fun _ ↦ bounded M) r (r+1) R β := by
  apply two_sided _ _ (mul_pos hm (Strips.coefficient_pos (r+1) hb)) (by omega) hr hb hm _
    (Lower.bounded_hard d r R hm hb) u hu _ (Level.budget r M (2*M) (H (d+1) β))
  · exact fun G ε he he' ↦ bounded_budget E r G (Nat.succ_pos d) hm.le hr.le β he he'
  · intro g; simp [Lower.bounded,abs_of_pos hm]
  · intro g v hv i; rw [embed_norm u hu]; exact hv i

/-- Theorem 6(ii) with the additional Euclidean Lipschitz constraint. -/
theorem lipschitz_optimal (d r : ℕ) (hm : 0 < M) (hl : 0 < L) (hr : 0 < R) (hb : 0 < β)
    (u : E) (hu : ‖u‖ = 1) :
    Theta (d:=d+1) (E:=E) (fun _ ↦ smooth M L R) r (r+2) R β := by
  apply two_sided _ _ (Strips.smoothConst_pos d (r+1) hm hl hr hb) (by omega) hr hb hm _
    (Lower.smooth_hard d r hm hl hr hb) u hu _ (Level.budget r M (L*H (d+1) R) (H (d+1) β))
  · exact fun G ε he he' ↦ smooth_budget E r G (Nat.succ_pos d) hm.le hl.le hr.le β he he'
  · intro g
    have h (x y : Rows (d+1) g) : 0 ≤ L * Strips.distance (key R x) (key R y) :=
      mul_nonneg hl.le (sqrt_nonneg _)
    simp [Lower.smooth,Lower.bounded,abs_of_pos hm,h]
  · intro g v hv
    refine ⟨fun i ↦ (embed_norm u hu v i).le.trans (hv.1 i), ?_⟩
    intro i j
    rw [embed_distance u hu,point_dist]
    exact hv.2 i j

end CertifiedAttention.Game
