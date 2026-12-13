module

public import CertifiedAttention.Padding
public import CertifiedAttention.Optimal

/-!
# Query complexity in any ambient dimension

Appending z zero coordinates changes neither the mesh nor the information
in a reply. A query projects to one of no larger norm. The axial hard
query remains available at the original scale.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Ambient
open Finset Real Adaptive Resolution RegularGrid Program Padding CertifiedAttention.Tree
open CertifiedAttention.Lattice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {d g n r p G z : ℕ} {M L R β ε : ℝ}

abbrev Query (d z : ℕ) := EuclideanSpace ℝ (Fin d ⊕ Fin z)

def data (z r : ℕ) (R : ℝ) (v : Rows d g → E) :=
  oracle (pad (Fin z) ∘ key R) r (fun i : RegularGrid.Node d g ↦ i.val) v

def targetValue (R : ℝ) (q : Query d z) (v : Rows d g → E) :=
  softmax (innerSL ℝ q ∘ vector (Fin z) ∘ point R) v

def budgets (z : ℕ) (V : (Rows d g → E) → Prop) (r : ℕ) (R β ε : ℝ) : Set ℕ :=
  {n | ∀ q : Query d z, R * ‖q‖ = β →
    ∃ alg : Strategy (RegularGrid.Node d g) (Answer (Fin d ⊕ Fin z) E r) (Result E),
      ∀ v, V v → let o := data z r R v
                 let y := run o alg
                 ‖targetValue R q v - y.output‖ ≤ y.error ∧ y.error ≤ ε ∧ cost o alg ≤ n}

theorem target_proj (q : Query d z) (v : Rows d g → E) :
    targetValue R q v = Game.targetValue R (restrict q) v := by
  unfold targetValue Game.targetValue
  congr 1
  funext i
  exact Padding.score q _

theorem data_expand (z r : ℕ) (R : ℝ) (v : Rows d g → E) :
    data z r R v = inflate (Fin z) ∘ Game.data r R v := replies _ _ _ _ _

theorem harder (z : ℕ) (V : (Rows d g → E) → Prop) :
    budgets z V r R β ε ⊆ Game.budgets V r R β ε := by
  intro n h q hq
  obtain ⟨alg,ha⟩ := h (vector (Fin z) q) (by rwa [vector_norm])
  refine ⟨simulate (fun _ ↦ inflate (Fin z)) id alg,fun v hv ↦ ?_⟩
  have hs := simulation (fun _ ↦ inflate (Fin z)) id alg (Game.data r R v)
  have he : (fun i ↦ inflate (Fin z) (Game.data r R v i)) = data z r R v :=
    (data_expand _ _ _ _).symm
  rw [he] at hs
  have hh := ha v hv
  dsimp only at hh ⊢
  rw [hs.1,hs.2,id_eq]
  rw [target_proj] at hh
  exact hh

theorem project_strategy (z : ℕ) (V : (Rows d g → E) → Prop) (hr : 0 ≤ R)
    (h : ∀ b, 0 ≤ b → b ≤ β → n ∈ Game.budgets V r R b ε) :
    n ∈ budgets z V r R β ε := by
  intro q hq
  obtain ⟨alg,ha⟩ := h (R * ‖restrict q‖) (by positivity)
    ((mul_le_mul_of_nonneg_left (restrict_le q) hr).trans_eq hq) (restrict q) rfl
  refine ⟨simulate (fun _ ↦ compress) id alg,fun v hv ↦ ?_⟩
  have hs := simulation (fun _ ↦ compress) id alg (data z r R v)
  have he : (fun i ↦ compress (data z r R v i)) = Game.data r R v := by
    funext i
    rw [data_expand,Function.comp_apply,Padding.inverse]
  rw [he] at hs
  dsimp only
  rw [hs.1,hs.2,id_eq,target_proj]
  exact ha v hv

theorem monotone (V : (Rows d g → E) → Prop) {n m : ℕ} (h : n ∈ Game.budgets V r R β ε)
    (hn : n ≤ m) : m ∈ Game.budgets V r R β ε := by
  intro q hq
  obtain ⟨a,ha⟩ := h q hq
  exact ⟨a,fun v hv ↦ ⟨(ha v hv).1,(ha v hv).2.1,(ha v hv).2.2.trans hn⟩⟩

theorem bound_mono {b B : ℝ} (d g p r : ℕ) (hm : 0 ≤ M) (hB : 0 ≤ B)
    (hb : 0 ≤ b) (hh : b ≤ β) (hε : 0 < ε) :
    Game.bound d g p (Level.budget r M B (Game.H d b)) ε ≤
    Game.bound d g p (Level.budget r M B (Game.H d β)) ε := by
  have he : 0 ≤ (ε⁻¹) ^ ((d:ℝ)/p) := by
    exact Real.rpow_nonneg (inv_nonneg.mpr (by positivity)) _
  have ht : 0 ≤ target d p (g^d) ε := le_min (by positivity) he
  have h₁ : Game.H d b ≤ Game.H d β := mul_le_mul_of_nonneg_left hh (by positivity)
  have h₂ : 0 ≤ Game.H d b := by unfold Game.H; positivity
  unfold Game.bound upperConst Level.budget Taylor.rem
  gcongr


def Theta (z : ℕ) (W : (g : ℕ) → (Rows d g → E) → Prop) (r p : ℕ) (R β : ℝ) :=
  ∃ k K ε₀ : ℝ, 0 < k ∧ 0 < K ∧ 0 < ε₀ ∧ ∀ (G : ℕ) (ε : ℝ), 0 < ε → ε < ε₀ →
    let costs := budgets z (W (2^G)) r R β ε
    let f := target d p ((2^G)^d) ε
    sInf costs ∈ costs ∧ k*f ≤ (sInf costs:ℕ) ∧ ((sInf costs:ℕ):ℝ) ≤ K*f

theorem transfer (z : ℕ) (W : (g : ℕ) → (Rows d g → E) → Prop) (hr : 0 ≤ R)
    (hm : 0 ≤ M) {B : ℝ} (hB : 0 ≤ B) (h : Game.Theta W r p R β)
    (hi : ∀ (G : ℕ) (ε b : ℝ), 0 < ε → ε ≤ 1 →
      ⌊Game.bound d (2^G) p (Level.budget r M B (Game.H d b)) ε⌋₊ ∈
        Game.budgets (W (2^G)) r R b ε) :
    Theta z W r p R β := by
  obtain ⟨k,_,ε₀,hk,_,he₀,h⟩ := h
  let C := Level.budget r M B (Game.H d β)
  have hK : 0 < upperConst d p 1 C := by unfold upperConst; positivity
  refine ⟨k,_,min 1 ε₀,hk,hK,by positivity,?_⟩
  intro G ε hε he
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp he
  have hb : ⌊Game.bound d (2^G) p C ε⌋₊ ∈ budgets z (W (2^G)) r R β ε :=
    project_strategy z _ hr fun b hb hh ↦ monotone _ (hi G ε b hε h₁.le)
      (Nat.floor_mono (bound_mono _ _ _ _ hm hB hb hh hε))
  have hn := Nat.sInf_mem (Set.nonempty_of_mem hb)
  refine ⟨hn,?_,?_⟩
  · exact (h G ε hε h₂).2.1.trans (Nat.cast_le.mpr (Nat.sInf_le (harder z _ hn)))
  · exact (Nat.cast_le.mpr (Nat.sInf_le hb)).trans (Nat.floor_le (by
      unfold Game.bound target; positivity))

/-- Zero padding by an arbitrary number of coordinates preserves both rates. -/
theorem both (z d r : ℕ) (hm : 0 < M) (hl : 0 < L) (hr : 0 < R) (hb : 0 < β)
    (u : E) (hu : ‖u‖ = 1) :
    Theta (d:=d+1) (E:=E) z (fun _ ↦ Game.bounded M) r (r+1) R β ∧
    Theta (d:=d+1) (E:=E) z (fun _ ↦ Game.smooth M L R) r (r+2) R β := by
  constructor
  · refine transfer z _ hr.le hm.le (B:=2*M) (by positivity)
      (Game.bounded_optimal d r hm hr hb u hu) ?_
    exact fun G ε b he he' ↦ Game.bounded_budget E r G (Nat.succ_pos d) hm.le hr.le b he he'
  · refine transfer z _ hr.le hm.le (B:=L*Game.H (d+1) R) (by unfold Game.H; positivity)
      (Game.lipschitz_optimal d r hm hl hr hb u hu) ?_
    exact fun G ε b he he' ↦
      Game.smooth_budget E r G (Nat.succ_pos d) hm.le hl.le hr.le b he he'

end CertifiedAttention.Ambient
