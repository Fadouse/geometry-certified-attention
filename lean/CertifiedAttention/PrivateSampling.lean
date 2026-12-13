module

public import CertifiedAttention.RandomRate

/-!
# Theorem 9 on a regular tree without public key rows

An index list for the first round and the singleton lookup are chosen
before either input array. Only first-round replies enter the proposal.
The estimator observes exactly the two batches, with a uniform cost.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Random
open Finset Adaptive Program Oracle Readout RegularGrid Block Resolution
open CertifiedAttention.Tree

variable {T D : Type} [Fintype T] [DecidableEq T] [Fintype D] [DecidableEq D]
    {Q E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup K] [NormedSpace ℝ K] {d b J r t m : ℕ} {H M L δ ε : ℝ}

def first (P : Layer T) (w : D → ℝ) (id : P.I → Q) (o : Q → Answer D E r) :=
  fun i ↦ access w (normalize (o (id i)))

def trial (P : Layer T) (w : D → ℝ) (id : P.I → Q) (row : T → Q) (o : Q → Answer D E r)
    (z : Fin m → Sigma P.J) :=
  let reply := fun i ↦ o (row (P.enum (z i)))
  finish r P z (first P w id o) (fun i ↦ affine w 0 (singletonKey (reply i)))
    (fun i ↦ singletonValue (reply i))

omit [Fintype T] in
theorem trial_eq (P : Layer T) (w : D → ℝ) (node : Q → Finset T) (id : P.I → Q)
    (row : T → Q) (hi : ∀ i, node (id i) = members P i) (hj : ∀ j, node (row j) = {j})
    (k : T → D → ℝ) (v : T → E) (z : Fin m → Sigma P.J) :
    trial P w id row (oracle k r node v) z =
      prediction (group P (scores k w)) (group P v) r z := by
  have hs (x) : singletonKey (oracle k r node v (row x)) = k x := by
    funext j
    simp only [singletonKey,oracle,hj,keySum,sum_singleton,coordinate]
  have hv (x) : singletonValue (oracle k r node v (row x)) = v x := by
    simp [singletonValue,oracle,hj,vectorRead,zeroIndex,mon]
  unfold trial first
  simp only [fields k w r node P id hi,hs,hv]
  rfl

def family (smooth : Bool) (M L : ℝ) (k : T → K) (v : T → E) :=
  (∀ i, ‖v i‖ ≤ M) ∧ (smooth = true → ∀ i j, ‖v i - v j‖ ≤ L * ‖k i - k j‖)

def powerOrder (r : ℕ) (smooth : Bool) := if smooth then r+2 else r+1

def leading (r : ℕ) (smooth : Bool) (M L H θ : ℝ) :=
  2 * Level.budget r M (if smooth then L*H else 2*M) θ

set_option maxHeartbeats 500000 in
theorem regular (smooth : Bool) (r : ℕ) (q : K →L[ℝ] ℝ)
    (coords : K → D → ℝ) (w : D → ℝ) (hq : ∀ x, q x = affine w 0 (coords x))
    (P : ℕ → Layer T) (node : Q → Finset T) (ha : Access P node J)
    (hd : 0 < d) (hn : Fintype.card T ≤ b*2^J) (hc : ∀ j, j ≤ J → Fintype.card (P j).I ≤ 2^j)
    (hH : 0 ≤ H) (hm : 0 ≤ M) (hl : 0 ≤ L) (hδ : 0 < δ) (he : 0 < ε) (he' : ε ≤ 1) :
    let p := powerOrder r smooth
    let C := leading r smooth M L H (‖q‖*H)
    let W := 2 * (upperConst d (2*p+d) b (C^2/δ) * target d (2*p+d) (Fintype.card T) (ε^2))
    ((Fintype.card T:ℝ) ≤ W ∧
      ∃ alg : Strategy Q (Answer D E r) (Result E), ∀ (k : T → K) v,
        run (oracle (coords ∘ k) r node v) alg = ⟨softmax (q ∘ k) v,0,Fintype.card T⟩ ∧
        cost (oracle (coords ∘ k) r node v) alg = Fintype.card T) ∨
    ∃ (t : ℕ) (id : (P (d*t)).I → Q) (row : T → Q),
      d*t ≤ J ∧ (Fintype.card (P (d*t)).I:ℝ) + 2^(d*t) ≤ W ∧
      ∀ (k : T → K) (v : T → E), Regular k P d b J H → family smooth M L k v →
        let F := P (d*t)
        let o := oracle (coords ∘ k) r node v
        let p' := propose F (first F w id o)
        (∀ i, 0 ≤ p' i) ∧ ∑ i, p' i = 1 ∧
          ∑ z : Fin (2^(d*t)) → Sigma F.J, law p' z *
            miss ε ‖softmax (q ∘ k) v - trial F w id row o z‖ ≤ δ := by
  let p := powerOrder r smooth
  let C := leading r smooth M L H (‖q‖*H)
  have hs (k : T → K) : scores (coords ∘ k) w = q ∘ k := funext fun _ ↦ (hq _).symm
  rcases Resolution.choose d (2*p+d) _ b J (by omega) (C:=C^2/δ)
    (show 0 < ε^2 by positivity) (by nlinarith) hn with h|⟨t,ht,hb,hw⟩
  · obtain ⟨alg,hAlg⟩ := scan (E:=E) r w node ha.1
    left
    refine ⟨?_,alg,fun k v ↦ ?_⟩
    · change (Fintype.card T:ℝ) ≤ 2*(upperConst d (2*p+d) b (C^2/δ) * _)
      linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card T)]
    · have hh := hAlg (coords ∘ k) v
      rw [← hs k]
      exact hh
  choose id hid using ha.2 _ ht
  choose row hrow using ha.1
  refine Or.inr ⟨t,id,row,ht,?_,fun k v hg hv ↦ ?_⟩
  · have hi := Nat.cast_le (α:=ℝ) |>.mpr (hc _ ht)
    push_cast at hi
    change _ ≤ 2 * (upperConst d (2*p+d) b (C^2/δ) * _)
    linarith
  let F := P (d*t)
  let B := if smooth then min (2*M) (L*H*scale t) else 2*M
  have mesh := hg.mesh _ ht
  rw [sweep hd] at mesh
  have hR (i j) : ‖group F v i j - mean (group F v i)‖ ≤ B := by
    have hy : ‖group F v i j - mean (group F v i)‖ ≤ 2*M :=
      (norm_sub_le _ _).trans ((add_le_add (hv.1 _) (mean_le _ (fun _ ↦ hv.1 _))).trans_eq (by ring))
    unfold B
    split
    next h =>
      refine le_min hy ?_
      rw [mul_assoc L]
      exact mean_diameter _ (fun j k ↦ (hv.2 h _ _).trans
        (mul_le_mul_of_nonneg_left (mesh i j k) hl)) j
    next => exact hy
  have hx (i j) : |dev (group F (q ∘ k) i) j| ≤ ‖q‖*H*scale t := by
    rw [mul_assoc]
    exact Level.score_radius q _ (mesh i) j
  have hb' : noise r M B (‖q‖*H*scale t) ≤ (C*scale t^p)^2 := by
    have ht₀ := scale_pos t
    cases smooth <;> simp only [B,C,leading,p,powerOrder,ite_true,Bool.false_eq_true,ite_false]
    · exact noise_rate hm (by positivity) (by positivity) (bounded_rate _ _ hm (by positivity))
    · exact noise_rate hm (by positivity) (by positivity)
        (lipschitz_rate _ _ hm (by positivity) (by positivity))
  dsimp only
  unfold first
  rw [proposal_eq _ _ _ _ _ id hid,hs k]
  refine ⟨nonnegative _,normalized _,?_⟩
  have hresult := guarantee (group F (q ∘ k)) (group F v) r
    (by positivity : 0 < 2^(d*t)) he (fun _ _ ↦ hv.1 _) hR hx
    (hb'.trans (variance_test _ _ _ hδ hb))
  rw [regroup F]
  refine le_trans (le_of_eq (sum_congr rfl fun z _ ↦ ?_)) hresult
  rw [trial_eq (P (d*t)) w node id row hid hrow, hs k]

end CertifiedAttention.Random
