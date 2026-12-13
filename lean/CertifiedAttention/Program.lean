module

public import CertifiedAttention.Decoder
public import CertifiedAttention.RegularGrid

/-!
# Implementing Algorithm 1 in the same decision-tree model as the lower bound

A batch queries each chosen index once. Node replies contain key moments
through degree r+1, mixed moments through degree r, and the optional value
statistics. A singleton gives the original key and value.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Program
open Finset Oracle Adaptive Readout Decoder RegularGrid CertifiedAttention.Tree

variable {I Q A B X Y : Type*}

theorem batch_fin (n : ℕ) (q : Fin n → Q) (finish : (Fin n → A) → X) :
    ∃ alg : Strategy Q A X, ∀ o, run o alg = finish (o ∘ q) ∧ cost o alg = n := by
  induction n with
  | zero =>
    refine ⟨.stop (finish Fin.elim0),fun o ↦ ⟨?_,rfl⟩⟩
    rw [run]
    exact congrArg finish (Subsingleton.elim _ _)
  | succ n ih =>
    choose next h using fun a ↦ ih (fun i ↦ q i.succ) (fun v ↦ finish (Fin.cons a v))
    refine ⟨.ask (q 0) next,fun o ↦ ?_⟩
    obtain ⟨hr,hc⟩ := h (o (q 0)) o
    refine ⟨?_,by simp only [cost,queries,List.length_cons]; exact congrArg Nat.succ hc⟩
    rw [run,hr]
    congr 1
    funext i
    cases i using Fin.cases <;> simp

theorem batch [Fintype I] (q : I → Q) (finish : (I → A) → X) :
    ∃ alg : Strategy Q A X, ∀ o, run o alg = finish (o ∘ q) ∧ cost o alg = Fintype.card I := by
  let e := Fintype.equivFin I
  obtain ⟨alg,h⟩ := batch_fin _ (q ∘ e.symm) (fun v ↦ finish (v ∘ e))
  exact ⟨alg, fun o ↦ ⟨by simpa [Function.comp_def] using (h o).1, (h o).2⟩⟩

/-- Simulate a richer reply using a per-query map and postprocess the final answer. -/
def simulate (φ : Q → A → B) (ψ : X → Y) : Strategy Q B X → Strategy Q A Y
  | .stop y => .stop (ψ y)
  | .ask q next => .ask q fun a ↦ simulate φ ψ (next (φ q a))

theorem simulation (φ : Q → A → B) (ψ : X → Y) (alg : Strategy Q B X) (o : Q → A) :
    run o (simulate φ ψ alg) = ψ (run (fun q ↦ φ q (o q)) alg) ∧
    cost o (simulate φ ψ alg) = cost (fun q ↦ φ q (o q)) alg := by
  induction alg with
  | stop => exact ⟨rfl,rfl⟩
  | ask q next ih =>
    obtain ⟨hr,hc⟩ := ih (φ q (o q))
    exact ⟨hr, congrArg Nat.succ hc⟩

/-- Uniform approximation and certification have the same probe budgets.
The certificate can always equal the requested tolerance. -/
theorem certification_iff {E : Type*} [NormedAddCommGroup E] (o : X → Q → A)
    (target : X → E) (ε : ℝ) (n : ℕ) :
    (∃ alg : Strategy Q A E, ∀ x, ‖target x - run (o x) alg‖ ≤ ε ∧ cost (o x) alg ≤ n) ↔
    (∃ alg : Strategy Q A (E × ℝ), ∀ x, let z := run (o x) alg
      ‖target x - z.1‖ ≤ z.2 ∧ z.2 ≤ ε ∧ cost (o x) alg ≤ n) := by
  constructor
  · rintro ⟨alg,h⟩
    let g := fun y : E ↦ (y,ε)
    refine ⟨simulate (fun _ ↦ id) g alg,fun x ↦ ?_⟩
    obtain ⟨hr,hc⟩ := simulation (fun _ ↦ id) g alg (o x)
    dsimp only
    rw [hr,hc]
    exact ⟨(h x).1,le_rfl,(h x).2⟩
  · rintro ⟨alg,h⟩
    refine ⟨simulate (fun _ ↦ id) Prod.fst alg,fun x ↦ ?_⟩
    obtain ⟨hr,hc⟩ := simulation (fun _ ↦ id) Prod.fst alg (o x)
    rw [hr,hc]
    exact ⟨(h x).1.trans (h x).2.1,(h x).2.2⟩

variable {T D K E : Type*} [Fintype D] [DecidableEq D] [DecidableEq T]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Answer (D E : Type*) [Fintype D] [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℕ) :=
  ℕ × (Index D (r+1) → ℝ) × VectorReply D E r

def keySum (k : T → D → ℝ) (r : ℕ) (P : Finset T) (ν : Index D (r+1)) :=
  ∑ i ∈ P, mon ν.val (k i)

def oracle (k : T → D → ℝ) (r : ℕ) (node : Q → Finset T) (v : T → E) (q : Q) : Answer D E r :=
  ((node q).card,keySum k r (node q),vectorRead k r (node q) v)

def normalize {r : ℕ} (a : Answer D E r) : Summary D E r :=
  ⟨a.1, fun ν ↦ (a.1:ℝ)⁻¹ * a.2.1 ν, fun ν ↦ (a.1:ℝ)⁻¹ • a.2.2.1 ν⟩

def singletonKey {r : ℕ} (a : Answer D E r) (i : D) :=
  a.2.1 ⟨(unitIndex i).val, (unitIndex i).property.trans (by omega)⟩

def singletonValue {r : ℕ} (a : Answer D E r) := a.2.2.1 (zeroIndex D r)

def Access (P : ℕ → Layer T) (node : Q → Finset T) (J : ℕ) :=
  (∀ i : T, ∃ q, node q = {i}) ∧ ∀ ℓ, ℓ ≤ J → ∀ i, ∃ q, node q = members (P ℓ) i

omit [DecidableEq D] in
theorem normalize_oracle (P : Layer T) (k : T → D → ℝ) (v : T → E) (r : ℕ)
    (node : Q → Finset T) (id : P.I → Q) (h : ∀ i, node (id i) = members P i) (i : P.I) :
    normalize (oracle k r node v (id i)) = store (group P k i) (group P v i) r := by
  have hi : Function.Injective (fun j : P.J i ↦ P.enum ⟨i,j⟩) := by
    intro j l he
    simpa using P.enum.injective he
  simp only [oracle,normalize,store,h,members,card_image_of_injective _ hi,card_univ,
    keySum,vectorRead,Finset.sum_image hi.injOn]
  congr 1
  funext ν
  simp [array,Block.weighted,Block.mean,group]

variable [Fintype T]

omit [DecidableEq T] in
theorem scan (r : ℕ) (w : D → ℝ) (node : Q → Finset T)
    (h : ∀ i, ∃ q, node q = {i}) :
    ∃ alg : Strategy Q (Answer D E r) (Result E), ∀ (k : T → D → ℝ) v,
      run (oracle k r node v) alg = ⟨softmax (fun i ↦ affine w 0 (k i)) v,0,Fintype.card T⟩ ∧
      cost (oracle k r node v) alg = Fintype.card T := by
  choose id hid using h
  obtain ⟨alg,ha⟩ := batch id (fun a : T → Answer D E r ↦
    (⟨softmax (fun i ↦ affine w 0 (singletonKey (a i))) (fun i ↦ singletonValue (a i)),
      0,Fintype.card T⟩ : Result E))
  refine ⟨alg,fun k v ↦ ⟨?_,(ha _).2⟩⟩
  rw [(ha _).1]
  have hk (i : T) : singletonKey (oracle k r node v (id i)) = k i := by
    funext j
    simp only [singletonKey,oracle,hid,keySum,sum_singleton,coordinate]
  have hv (i : T) : singletonValue (oracle k r node v (id i)) = v i := by
    simp [singletonValue,oracle,hid,vectorRead,zeroIndex,mon]
  simp only [Function.comp_apply,hk,hv]

/-- A single strategy works for every key and value array on this topology. -/
theorem implement (coords : K → D → ℝ) (q : K →L[ℝ] ℝ) (w : D → ℝ)
    (hq : ∀ x, q x = affine w 0 (coords x)) (P : ℕ → Layer T)
    (r d J : ℕ) (H M : ℝ) (R : ℝ → ℝ) (ε : ℝ) (node : Q → Finset T)
    (ha : Access P node J) :
    ∃ alg : Strategy Q (Answer D E r) (Result E), ∀ (k : T → K) v,
      let result := algorithm k P q v r d J H M R ε
      run (oracle (coords ∘ k) r node v) alg = result ∧
      cost (oracle (coords ∘ k) r node v) alg = result.probes := by
  classical
  let B := fun ℓ ↦ let h := diameter H d ℓ; Level.budget r M (R h) (‖q‖*h)
  by_cases h : ∃ ℓ, cheap (Fintype.card T) J B ε ℓ
  · let ℓ := Nat.find h
    choose id hid using ha.2 ℓ (Nat.find_spec h).1
    let δ := diameter H d ℓ
    obtain ⟨alg,hb⟩ := batch id (fun a : (P ℓ).I → Answer D E r ↦
      decode w (fun i ↦ normalize (a i)) M (R δ) (‖q‖*δ))
    refine ⟨alg,fun k v ↦ ?_⟩
    dsimp only [algorithm]
    rw [select,dite_eq_left h]
    refine ⟨?_,(hb _).2⟩
    rw [(hb _).1]
    simp only [Function.comp_apply, normalize_oracle (P ℓ) _ _ _ node id hid]
    exact Decoder.report k coords q w hq v P r d ℓ H M R
  · obtain ⟨alg,hs⟩ := scan (E:=E) r w node ha.1
    refine ⟨alg,fun k v ↦ ?_⟩
    dsimp only [algorithm]
    rw [select,dite_eq_right h]
    have he : (fun i ↦ affine w 0 ((coords ∘ k) i)) = q ∘ k := funext fun _ ↦ (hq _).symm
    simpa only [he] using hs (coords ∘ k) v

end CertifiedAttention.Program
