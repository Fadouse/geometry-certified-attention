module

public import CertifiedAttention.Program
public import CertifiedAttention.Lower

/-!
# The minimax cost on a fixed grid

The integer budget is chosen before the query. A strategy may depend on
that query, the entire grid and the tolerance, and must certify every
admissible value array. Both bounds use the same vector oracle.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Game
open Finset Real Adaptive Resolution RegularGrid Program CertifiedAttention.Tree
open CertifiedAttention.Lattice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {d g r G : ℕ} {M L R β ε : ℝ}

abbrev Query (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Algorithm (d g r : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Strategy (RegularGrid.Node d g) (Answer (Fin d) E r) (Result E)

def data (r : ℕ) (R : ℝ) (v : Rows d g → E) :=
  oracle (key R) r (fun i : RegularGrid.Node d g ↦ i.val) v

def targetValue (R : ℝ) (q : Query d) (v : Rows d g → E) :=
  softmax (innerSL ℝ q ∘ point R) v

def bounded (M : ℝ) (v : Rows d g → E) := ∀ i, ‖v i‖ ≤ M

def smooth (M L R : ℝ) (v : Rows d g → E) :=
  bounded M v ∧ ∀ i j, ‖v i - v j‖ ≤ L * ‖point R i - point R j‖

def budgets (V : (Rows d g → E) → Prop) (r : ℕ) (R β ε : ℝ) : Set ℕ :=
  {n | ∀ q : Query d, R * ‖q‖ = β →
    ∃ alg : Algorithm d g r E, ∀ v, V v →
      let o := data r R v
      let z := run o alg
      ‖targetValue R q v - z.output‖ ≤ z.error ∧ z.error ≤ ε ∧ cost o alg ≤ n}

def optimum (V : (Rows d g → E) → Prop) (r : ℕ) (R β ε : ℝ) :=
  sInf (budgets V r R β ε)

theorem query (q x : Query d) :
    innerSL ℝ q x = Readout.affine q.ofLp 0 x.ofLp := by
  rw [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
    Readout.affine, zero_add]
  rfl

theorem access (P : ℕ → Layer (Rows d g)) (hp : ∀ ℓ, Allow (P ℓ)) (J : ℕ) :
    Access P (fun i : RegularGrid.Node d g ↦ i.val) J := by
  exact ⟨fun i ↦ ⟨⟨{i},singleton_box i⟩,rfl⟩,
    fun ℓ _ i ↦ ⟨⟨_,hp ℓ i⟩,rfl⟩⟩

def bound (d g p : ℕ) (C ε : ℝ) := upperConst d p 1 C * target d p (g^d) ε
def H (d : ℕ) (R : ℝ) := 4 * √(d:ℝ) * R

theorem achieve (V : (Rows d g → E) → Prop) (r J : ℕ) (R β M ε : ℝ)
    (P : ℕ → Layer (Rows d g)) (hp : ∀ ℓ, Allow (P ℓ)) (rad : ℝ → ℝ) (W : ℝ)
    (h : ∀ (q : Query d), R * ‖q‖ = β → ∀ v, V v →
      correct (targetValue R q v) ε W
        (algorithm (point R) P (innerSL ℝ q) v r d J (H d R) M rad ε)) :
    ⌊W⌋₊ ∈ budgets V r R β ε := by
  intro q hq
  obtain ⟨alg,ha⟩ := implement (E:=E) (fun x : Query d ↦ x.ofLp) (innerSL ℝ q)
    q.ofLp (query q) P r d J (H d R) M rad ε _ (access P hp J)
  refine ⟨alg,fun v hv ↦ ?_⟩
  obtain ⟨hr,hc⟩ := ha (point R) v
  have hres := h q hq v hv
  change run (data r R v) alg = _ at hr
  change cost (data r R v) alg = _ at hc
  dsimp only
  rw [hr,hc]
  exact ⟨hres.1,hres.2.1,Nat.le_floor hres.2.2⟩

theorem bounded_budget (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r G : ℕ) (hd : 0 < d) (hm : 0 ≤ M) (hr : 0 ≤ R) (β : ℝ)
    (he : 0 < ε) (he' : ε ≤ 1) :
    ⌊bound d (2^G) (r+1) (Level.budget r M (2*M) (H d β)) ε⌋₊ ∈
      budgets (d:=d) (g:=2^G) (E:=E) (bounded M) r R β ε := by
  obtain ⟨P,hg,hp⟩ := layers G hd hr
  apply achieve _ _ (d*G) _ _ _ _ P hp (fun _ ↦ 2*M)
  intro q hq v hv
  have h := bounded_upper (point R) P (innerSL ℝ q) v r d (d*G) (H d R) M hg he he'
    (by unfold H; positivity) hm hv
  have hz : ‖innerSL ℝ q‖ * H d R = H d β := by
    rw [innerSL_apply_norm,← hq]; unfold H; ring
  rw [hz,show Fintype.card (Rows d (2^G)) = (2^G)^d by simp [Rows]] at h
  exact h

theorem smooth_budget (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r G : ℕ) (hd : 0 < d) (hm : 0 ≤ M) (hl : 0 ≤ L) (hr : 0 ≤ R) (β : ℝ)
    (he : 0 < ε) (he' : ε ≤ 1) :
    ⌊bound d (2^G) (r+2) (Level.budget r M (L*H d R) (H d β)) ε⌋₊ ∈
      budgets (d:=d) (g:=2^G) (E:=E) (smooth M L R) r R β ε := by
  obtain ⟨P,hg,hp⟩ := layers G hd hr
  apply achieve _ _ (d*G) _ _ _ _ P hp (fun h ↦ min (2*M) (L*h))
  intro q hq v hv
  have h := lipschitz_upper (point R) P (innerSL ℝ q) v r d (d*G) (H d R) M hg he he'
    (by unfold H; positivity) hm hv.1 hl hv.2
  have hz : ‖innerSL ℝ q‖ * H d R = H d β := by
    rw [innerSL_apply_norm,← hq]; unfold H; ring
  rw [hz,show Fintype.card (Rows d (2^G)) = (2^G)^d by simp [Rows]] at h
  exact h

end CertifiedAttention.Game
