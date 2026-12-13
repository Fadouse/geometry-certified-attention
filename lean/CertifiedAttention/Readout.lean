module

public import CertifiedAttention.Level

/-!
# Evaluation from the moment arrays in Definition 5

A word in coordinates and a constant expands a power of an affine score.
Counting occurrences reduces every word to one stored multi-index. Entries
outside the available degree may be filled arbitrarily.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Readout
open Finset Real Node Block Taylor

variable {D J E : Type*} [Fintype D] [Fintype J]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

def mon (ν : D → ℕ) (k : D → ℝ) := ∏ i, k i ^ ν i
def affine (q : D → ℝ) (c : ℝ) (k : D → ℝ) := c + ∑ i, q i * k i
def augment {α : Type*} (k : D → α) (x : α) : Option D → α
  | none => x
  | some i => k i

variable [DecidableEq D]

def index {n : ℕ} (f : Fin n → Option D) (i : D) := #{j | f j = some i}

theorem degree {n : ℕ} (f : Fin n → Option D) : ∑ i, index f i ≤ n := by
  have h := sum_card_fiberwise_eq_card_filter univ univ f
  rw [Fintype.sum_option] at h
  simp only [mem_univ, filter_true, card_univ, Fintype.card_fin] at h
  exact (Nat.le_add_left _ _).trans h.le

theorem word {n : ℕ} (f : Fin n → Option D) (k : D → ℝ) :
    ∏ j, augment k 1 (f j) = mon (index f) k := by
  rw [← prod_fiberwise univ f (fun j ↦ augment k 1 (f j)), Fintype.prod_option]
  have h (i : Option D) : ∏ j : Fin n with f j = i, augment k 1 (f j) =
      (augment k 1 i)^#{j | f j = i} := by
    rw [← prod_const]
    exact prod_congr rfl fun j hj ↦ by rw [(mem_filter.mp hj).2]
  simp only [h]
  simp only [augment, one_pow, one_mul, mon, index]

theorem expand (n : ℕ) (q : D → ℝ) (c : ℝ) (k : D → ℝ) :
    affine q c k ^ n =
    ∑ f : Fin n → Option D, (∏ j, augment q c (f j)) * mon (index f) k := by
  have h : affine q c k = ∑ i, augment q c i * augment k 1 i := by
    simp [Fintype.sum_option, augment, affine]
  rw [h, show ∀ a : ℝ, a^n = ∏ _ : Fin n, a from fun _ ↦ by simp]
  rw [Fintype.prod_sum (fun _ : Fin n ↦ fun i ↦ augment q c i * augment k 1 i)]
  simp only [prod_mul_distrib, word]

omit [DecidableEq D] in
theorem weighted_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (x : ι → J → ℝ)
    (v : J → E) :
    weighted (fun j ↦ ∑ i ∈ s, c i * x i j) v =
      ∑ i ∈ s, c i • weighted (x i) v := by
  simp only [weighted, mean, sum_smul, mul_smul]
  rw [sum_comm, smul_sum]
  exact sum_congr rfl fun i _ ↦ by rw [← smul_sum, smul_comm]

def valid (r : ℕ) (k : J → D → ℝ) (v : J → E) (S : (D → ℕ) → E) :=
  ∀ ν, (∑ i, ν i) ≤ r → S ν = weighted (fun j ↦ mon ν (k j)) v

def power (S : (D → ℕ) → E) (n : ℕ) (q : D → ℝ) (c : ℝ) :=
  ∑ f : Fin n → Option D, (∏ j, augment q c (f j)) • S (index f)

def evaluate (S : (D → ℕ) → E) (r : ℕ) (q : D → ℝ) (c : ℝ) :=
  ∑ n ∈ range (r+1), (n.factorial : ℝ)⁻¹ • power S n q c

variable {k : J → D → ℝ} {v : J → E} {S : (D → ℕ) → E} {r : ℕ}

theorem read_power (hS : valid r k v S) {n : ℕ} (hn : n ≤ r) (q : D → ℝ) (c : ℝ) :
    power S n q c = weighted (fun j ↦ affine q c (k j)^n) v := by
  simp only [expand]
  rw [weighted_sum univ (fun f : Fin n → Option D ↦ ∏ i, augment q c (f i))
      (fun f j ↦ mon (index f) (k j)) v]
  exact sum_congr rfl fun f _ ↦ by rw [hS _ ((degree f).trans hn)]

theorem read_poly (hS : valid r k v S) {l : ℕ} (hl : l ≤ r) (q : D → ℝ) (c : ℝ) :
    evaluate S l q c = weighted (fun j ↦ poly l (affine q c (k j))) v := by
  simp only [poly, div_eq_inv_mul]
  rw [weighted_sum (range (l+1)) (fun n ↦ (n.factorial : ℝ)⁻¹)
      (fun n j ↦ affine q c (k j)^n) v]
  exact sum_congr rfl fun n hn ↦ by
    rw [read_power hS ((Nat.le_of_lt_succ (mem_range.mp hn)).trans hl)]

omit [DecidableEq D] in
theorem read_mean (hS : valid r k v S) : S 0 = mean v := by
  simpa [weighted, mon] using hS 0 (by simp)

omit [DecidableEq D] in
theorem ones (x : J → ℝ) : weighted x (fun _ ↦ (1:ℝ)) = avg x := by
  simp [weighted, mean, avg, div_eq_inv_mul]

theorem read_cell (hS : valid r k v S) {A : (D → ℕ) → ℝ}
    (hA : valid (r+1) k (fun _ ↦ 1) A) (q : D → ℝ) :
    let s := fun j ↦ affine q 0 (k j)
    let c := -power A 1 q 0
    power A 1 q 0 = avg s ∧ S 0 = mean v ∧
    evaluate A (r+1) q c = approx (r+1) s ∧
    evaluate S r q c - evaluate A r q c • S 0 = response (poly r) s v := by
  dsimp only
  rw [read_power hA (by omega), read_mean hS, read_poly hS le_rfl, read_poly hA le_rfl,
      read_poly hA (Nat.le_succ _), response, weighted_sub]
  simp only [pow_one, ones, approx, dev, affine, zero_add, sub_eq_add_neg, add_comm, and_self]

end CertifiedAttention.Readout
