module

public import CertifiedAttention.Coarse

/-!
# Fine rows and an optional sample of the remaining vector

Anchor and sample indices are real singleton requests. The proof computes
the anchor correction from the known residual coefficients and proves
the error for any admissible values.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Price
open Finset Adaptive Block Program Oracle RegularGrid Boxes CertifiedAttention.Tree
open CertifiedAttention.Random

variable {Q E : Type*} {T D : Type} [Fintype T] [Nonempty T] [Fintype D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r m : ℕ} {price B R ε δ W : ℝ}

theorem map {X Y A Z : Type*} {o : X → Q → A} {fee : Q → ℝ} {g : X → Y}
    (h : buys o fee g W) (f : Y → Z) : buys o fee (fun x ↦ f (g x)) W := by
  simpa only [add_zero] using combine h (free ()) (fun a _ ↦ f a)

omit [Fintype T] [Nonempty T] in
theorem rows {I : Type} [Fintype I] (k : T → D → ℝ) (node : Q → Finset T)
    (hr : ∀ i, ∃ j, node j = {i}) (request : I → T) :
    buys (oracle k r node) (charge node price) (fun v : T → E ↦ v ∘ request)
      (Fintype.card I:ℝ) := by
  choose id hid using hr
  have he (v : T → E) (i : I) :
      singletonValue (oracle k r node v (id (request i))) = v (request i) := by
    simp [singletonValue,oracle,hid,vectorRead,zeroIndex,Readout.mon]
  have hg : (fun v : T → E ↦ v ∘ request) =
      (fun v i ↦ singletonValue ((oracle k r node v ∘ (id ∘ request)) i)) :=
    funext fun v ↦ funext fun i ↦ (he v i).symm
  rw [hg,← mul_one (Fintype.card I:ℝ)]
  exact batch_le (id ∘ request) (fun y i ↦ singletonValue (y i))
    (fun _ ↦ by simp [charge,hid])

omit [Nonempty T] in
theorem scan (rand : Bool) (k : T → D → ℝ) (node : Q → Finset T)
    (hr : ∀ i, ∃ j, node j = {i}) (s : T → ℝ) (V : (T → E) → Prop)
    (he : 0 ≤ ε) (hd : 0 ≤ δ) :
    attainable rand (oracle k r node) (charge node price) V (softmax s) ε δ
      (Fintype.card T:ℝ) :=
  exact_cost _ _ _ (map (rows k node hr id) (softmax s)) he hd

theorem fine (rand : Bool) (k : T → D → ℝ) (node : Q → Finset T)
    (hr : ∀ i, ∃ j, node j = {i}) (s b : T → ℝ) (P : Layer T)
    (V : (T → E) → Prop) (ha : buys (oracle k r node) (charge node price) (head (E:=E) s b) W)
    (hc : ∀ i, |Price.residual s b i| ≤ B) (hB : 0 ≤ B)
    (hv : ∀ v, V v → ∀ i j j', ‖group P v i j - group P v i j'‖ ≤ R)
    (hm : 0 < m) (he : 0 < ε)
    (ht : (B*R)^2 ≤ ε^2 * (if rand then m*δ else 1)) :
    attainable rand (oracle k r node) (charge node price) V (softmax s) ε δ
      (W + Fintype.card P.I + draws rand m) := by
  classical
  let owner (x : T) := (P.enum.symm x).1
  let pick (i : P.I) := P.enum ⟨i,Classical.arbitrary (P.J i)⟩
  let w := Price.residual s b
  let known (a : E × (P.I → E)) := a.1 + mean (fun i ↦ w i • a.2 (owner i))
  let g (v : T → E) := known (head s b v, v ∘ pick)
  let y (v : T → E) (x : T) := w x • (v x - v (pick (owner x)))
  have buy := combine ha (rows k node hr pick) Prod.mk
  refine correct rand hm V _ g y (map buy known) (fun v ↦ ?_) (fun v h i ↦ ?_)
    (fun t ↦ ?_) he ht
  · rw [decompose s b v]
    simp only [g,y,known,Function.comp_apply,smul_sub,mean_sub,w,add_assoc,add_sub_cancel]
  · unfold y
    rw [norm_smul,Real.norm_eq_abs]
    refine mul_le_mul (hc i) ?_ (norm_nonneg _) hB
    obtain ⟨⟨i,j⟩,rfl⟩ := P.enum.surjective i
    simp only [owner,Equiv.symm_apply_apply,pick]
    exact hv _ h _ _ _
  · have hd := rows (r:=r) (price:=price) (E:=E) k node hr t
    rw [Fintype.card_fin] at hd
    let finish := fun (a : E × (P.I → E)) (z : Fin m → E) ↦
      known a + (m:ℝ)⁻¹ • ∑ j, w (t j) • (z j-a.2 (owner (t j)))
    exact combine buy hd finish

end CertifiedAttention.Price
