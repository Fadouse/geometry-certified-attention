module

public import CertifiedAttention.VectorOracle

/-!
# Algorithm 1 as a function of the two finite arrays

This module separates preprocessing from the query. The decoder's arguments
contain no key or value rows. The last equality identifies its prediction,
certificate and number of probes with the proved level report.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Decoder
open Finset Real Node Block Readout Taylor Oracle Attention Level

variable {D I J E T : Type*} [Fintype D] [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Summary (D E : Type*) [Fintype D] (r : ℕ) where
  size : ℕ
  keys : Index D (r+1) → ℝ
  mixed : Index D r → E

def array (k : J → D → ℝ) (v : J → E) (r : ℕ) (ν : Index D r) :=
  weighted (fun j ↦ mon ν.val (k j)) v

def store (k : J → D → ℝ) (v : J → E) (r : ℕ) : Summary D E r :=
  ⟨Fintype.card J, array k (fun _ ↦ 1) (r+1), array k v r⟩

def extend {r : ℕ} (f : Index D r → E) (ν : D → ℕ) :=
  if h : (∑ j, ν j) ≤ r then f ⟨ν,h⟩ else 0

theorem array_valid (k : J → D → ℝ) (v : J → E) (r : ℕ) :
    valid r k v (extend (array k v r)) := by
  intro ν h
  simp [extend,h,array]

structure Fields (E : Type*) where
  A : ℝ
  lo : ℝ
  hi : ℝ
  value : E
  correction : E

variable [DecidableEq D]

def query {r : ℕ} (q : D → ℝ) (θ : ℝ) (S : Summary D E r) : Fields E :=
  let K := extend S.keys
  let V := extend S.mixed
  let a := power K 1 q 0
  let t := evaluate K (r+1) q (-a)
  let b := rem (r+1) θ
  ⟨S.size * exp a, max 1 (t-b), t+b, V 0, evaluate V r q (-a) - evaluate K r q (-a) • V 0⟩

def ideal (s : J → ℝ) (v : J → E) (r : ℕ) (θ : ℝ) : Fields E :=
  ⟨offset s, lower r θ s, upper r θ s, mean v, response (poly r) s v⟩

theorem cell (q : D → ℝ) (k : J → D → ℝ) (v : J → E) (r : ℕ) (θ : ℝ) :
    query q θ (store k v r) = ideal (fun j ↦ affine q 0 (k j)) v r θ := by
  have h := read_cell (array_valid k v r) (array_valid k (fun _ ↦ (1:ℝ)) (r+1)) q
  dsimp only at h
  obtain ⟨ha,hv,ht,hc⟩ := h
  rw [ha] at ht hc
  rw [hv] at hc
  simp only [query,store,ideal,offset,lower,upper,hc,ht,hv,ha]

def combine (F : I → Fields E) (M R b : ℝ) : Tree.Result E :=
  let U := ∑ i, (F i).A * (F i).hi
  let N := ∑ i, (F i).A • ((F i).hi • (F i).value + (F i).correction)
  let B := ∑ i, (F i).A * (2*M*((F i).hi-(F i).lo)+R*b)
  ⟨U⁻¹ • N, B/U, Fintype.card I⟩

def decode {r : ℕ} (q : D → ℝ) (data : I → Summary D E r) (M R θ : ℝ) : Tree.Result E :=
  combine (fun i ↦ query q θ (data i)) M R (rem r θ)

theorem level {J : I → Type*} [∀ i, Fintype (J i)]
    (q : D → ℝ) (k : ∀ i, J i → D → ℝ) (v : ∀ i, J i → E) (r : ℕ) (M R θ : ℝ) :
    let s := fun i j ↦ affine q 0 (k i j)
    decode q (fun i ↦ store (k i) (v i) r) M R θ =
      ⟨prediction s v r θ, price s r M R θ, Fintype.card I⟩ := by
  simp only [decode, cell]
  rfl

theorem report {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (k : T → K) (coords : K → D → ℝ) (q : K →L[ℝ] ℝ) (w : D → ℝ)
    (hq : ∀ x, q x = affine w 0 (coords x)) (v : T → E) (P : ℕ → Tree.Layer T)
    (r d ℓ : ℕ) (H M : ℝ) (R : ℝ → ℝ) :
    let h := Tree.diameter H d ℓ
    decode w (fun i ↦ store (Tree.group (P ℓ) (coords ∘ k) i)
        (Tree.group (P ℓ) v i) r) M (R h) (‖q‖*h) =
      Tree.report k P q v r d H M R ℓ := by
  dsimp only
  rw [level]
  have hs : (fun i j ↦ affine w 0 (Tree.group (P ℓ) (coords ∘ k) i j)) =
      Tree.group (P ℓ) (q ∘ k) := by
    funext i j
    exact (hq _).symm
  rw [hs]
  rfl

end CertifiedAttention.Decoder
