module

public import CertifiedAttention.RandomProgram

/-!
# Upper bound with one draw per summary in the budget

The draws use a piecewise constant law from the key means. Their count
equals the number of cells in a complete cubic level. The level itself
depends only on the public parameters.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Random
open Finset Real Program Oracle Resolution RegularGrid Block Taylor
open CertifiedAttention.Tree CertifiedAttention.Lattice

variable {d r p G g m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {L M R β ε δ C : ℝ}

def Uniform (W : (g : ℕ) → (Rows d g → E) → Prop) (r p : ℕ) (R β C : ℝ) :=
  ∀ (g t : ℕ) (q : Game.Query d), R * ‖q‖ ≤ β →
  ∀ P : Layer (Rows d g), (∀ i j k, ‖group P (point R) i j - group P (point R) i k‖ ≤
    Game.H d R * scale t) → ∃ M B : ℝ,
    noise r M B (Game.H d β * scale t) ≤ (C * scale t^p)^2 ∧
    ∀ v, W g v → (∀ i j, ‖group P v i j‖ ≤ M) ∧
      ∀ i j, ‖group P v i j - mean (group P v i)‖ ≤ B

theorem noise_rate {r t p : ℕ} {M B θ : ℝ} (hm : 0 ≤ M) (hb : 0 ≤ B) (ht : 0 ≤ θ)
    (h : Level.budget r M B θ ≤ C * scale t^p) :
    noise r M B θ ≤ (2*C * scale t^p)^2 := by
  refine (noise_le _ hm hb ht).trans (pow_le_pow_left₀ ?_ ?_ 2)
  · have h₁ := rem_nonneg r ht
    have h₂ := rem_nonneg (r+1) ht
    unfold Level.budget
    positivity
  · rw [mul_assoc _ C]
    exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem score_cap (t : ℕ) (q : Game.Query d) (hq : R * ‖q‖ ≤ β)
    (P : Layer (Rows d g)) (hm : ∀ i j k, ‖group P (point R) i j - group P (point R) i k‖ ≤
      Game.H d R * scale t) (i : P.I) (j : P.J i) :
    |dev (group P (scores (key R) q.ofLp) i) j| ≤ Game.H d β * scale t := by
  have he : group P (scores (key R) q.ofLp) i = fun k ↦ innerSL ℝ q (group P (point R) i k) :=
    funext fun k ↦ (Game.query q (group P (point R) i k)).symm
  rw [he]
  refine (Level.score_radius _ _ (hm i) j).trans ?_
  rw [innerSL_apply_norm,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (scale_pos t).le
  unfold Game.H
  linarith only [mul_le_mul_of_nonneg_left hq (Real.sqrt_nonneg (d:ℝ))]

theorem uniform_bounded (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (d r : ℕ) (hm : 0 ≤ M) (hb : 0 ≤ β) :
    Uniform (E:=E) (d:=d) (fun _ ↦ Game.bounded M) r (r+1) R β
      (2 * Level.budget r M (2*M) (Game.H d β)) := by
  intro g t q hq P hk
  have ht : 0 ≤ Game.H d β := by unfold Game.H; positivity
  refine ⟨M,2*M,noise_rate hm (by positivity) (mul_nonneg ht (scale_pos _).le)
    (bounded_rate r t hm ht),fun v hv ↦ ⟨fun _ _ ↦ hv _,fun i j ↦ ?_⟩⟩
  exact (norm_sub_le _ _).trans ((add_le_add (hv _) (mean_le _ (fun _ ↦ hv _))).trans_eq (by ring))

theorem uniform_lipschitz (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (d r : ℕ) (hm : 0 ≤ M) (hl : 0 ≤ L) (hr : 0 ≤ R) (hb : 0 ≤ β) :
    Uniform (E:=E) (d:=d) (fun _ ↦ Game.smooth M L R) r (r+2) R β
      (2 * Level.budget r M (L*Game.H d R) (Game.H d β)) := by
  intro g t q hq P hk
  have ht : 0 ≤ Game.H d β := by unfold Game.H; positivity
  have hL : 0 ≤ L*Game.H d R := by unfold Game.H; positivity
  have ht' := scale_pos t
  refine ⟨M,min (2*M) (L*Game.H d R*scale t),noise_rate hm (by positivity)
    (mul_nonneg ht ht'.le) (lipschitz_rate r t hm ht hL),fun v hv ↦
    ⟨fun _ _ ↦ hv.1 _,fun i j ↦ le_min ?_ ?_⟩⟩
  · exact (norm_sub_le _ _).trans ((add_le_add (hv.1 _)
      (mean_le _ (fun _ ↦ hv.1 _))).trans_eq (by ring))
  · rw [mul_assoc L]
    exact mean_diameter _ (fun j k ↦ (hv.2 _ _).trans (mul_le_mul_of_nonneg_left (hk i j k) hl)) j

theorem variance_test (t d p : ℕ) (hd : 0 < δ)
    (h : C^2 / δ * scale t ^ (2*p+d) ≤ ε^2) :
    (C * scale t^p)^2 ≤ ((2^(d*t):ℕ):ℝ) * ε^2 * δ := by
  rw [pow_add,Nat.mul_comm 2 p,pow_mul,show scale t ^ d = ((2:ℝ)^(d*t))⁻¹ by
    rw [scale,inv_pow,← pow_mul,Nat.mul_comm],← div_eq_mul_inv,← mul_div_assoc,div_le_iff₀ (by positivity),
    div_mul_eq_mul_div,div_le_iff₀ hd] at h
  push_cast
  rw [mul_pow]
  linarith

def upper (d p : ℕ) (C δ : ℝ) := 2 * upperConst d (2*p+d) 1 (C^2/δ)

theorem upper_pos (d p : ℕ) (C δ : ℝ) : 0 < upper d p C δ := by
  unfold upper upperConst
  positivity

theorem achieve (W : (g : ℕ) → (Rows d g → E) → Prop)
    (hd : 0 < d) (hr : 0 ≤ R) (hδ : 0 < δ) (he : 0 < ε) (he' : ε ≤ 1)
    (hw : Uniform W r p R β C) (G : ℕ) (q : Game.Query d) (hq : R * ‖q‖ ≤ β) :
    possible (W (2^G)) (Game.data r R) (Game.targetValue R q) ε δ
      ⌊upper d p C δ * target d (2*p+d) ((2^G)^d) (ε^2)⌋₊ := by
  let n := (2^G)^d
  let B := upperConst d (2*p+d) 1 (C^2/δ) * target d (2*p+d) n (ε^2)
  let node := fun i : RegularGrid.Node d (2^G) ↦ i.val
  have hrow (i) : ∃ j, node j = {i} := ⟨⟨{i},singleton_box i⟩,rfl⟩
  have heq : Game.targetValue (E:=E) R q = softmax (scores (T:=Rows d (2^G)) (key R) q.ofLp) := by
    unfold Game.targetValue
    rw [show (innerSL ℝ q ∘ point R : Rows d (2^G) → ℝ) = scores (key R) q.ofLp from
      funext fun i ↦ Game.query q (point R i)]
  rw [heq,upper,mul_assoc]
  have hh := Resolution.choose d (2*p+d) n 1 (d*G) (by omega) (C:=C^2/δ)
    (show 0 < ε^2 by positivity) (by nlinarith) (by unfold n; rw [one_mul,← pow_mul,Nat.mul_comm])
  rcases hh with h | ⟨t,ht,hc,hk⟩
  · apply exact_scan _ _ _ node hrow _ _ he.le hδ.le
    apply Nat.le_floor
    rw [show Fintype.card (Rows d (2^G)) = n by simp [n,Rows]]
    change (n:ℝ) ≤ 2*B
    change (n:ℝ) ≤ B at h
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  · obtain ⟨P,hg,ha⟩ := layers G hd hr
    have mesh := hg.mesh (d*t) ht
    rw [sweep hd] at mesh
    obtain ⟨M',B',hnoise,hv⟩ := hw _ _ q hq _ mesh
    refine level _ _ _ node (P (d*t)) hrow (fun i ↦ ⟨⟨_,ha _ i⟩,rfl⟩)
      (show 0 < 2^(d*t) by positivity) ?_ _ he (hnoise.trans (variance_test t d p hδ hc))
        (score_cap t q hq _ mesh) hv
    apply Nat.le_floor
    refine (Nat.cast_le.mpr (Nat.add_le_add (hg.count (d*t) ht) (le_refl (2^(d*t))))).trans ?_
    push_cast
    linarith

end CertifiedAttention.Random
