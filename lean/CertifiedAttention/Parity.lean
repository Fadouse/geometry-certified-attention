module

public import CertifiedAttention.Mass

/-!
# Parity annihilates every lower-degree mixed moment

The keys may be any affine image of the independent signs with arbitrary
offset and coefficients depending on the fixed digits. A multi-index of
degree below s expands to words, each omitting one of the s signs.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Hidden
open Finset Real Readout Oracle

abbrev Bits (s : ℕ) := Fin s → Bool

variable {s : ℕ} {D C J T : Type*} [Fintype D] [Fintype J]

def parity (b : Bits s) := ∏ j, digit (b j)
def field (w : Fin s → ℝ) (b : Bits s) := ∑ j, w j * digit (b j)

theorem digit_abs (b : Bool) : |digit b| = 1 := by cases b <;> simp [digit]
theorem parity_abs (b : Bits s) : |parity b| = 1 := by simp [parity, abs_prod, digit_abs]

def Affine (k : Bits s → D → ℝ) :=
  ∀ i, ∃ a w, ∀ b, k b i = a + field w b

omit [Fintype D] in
theorem constant_affine (i : D) (k : Bits s → D → ℝ) (x : ℝ) (h : ∀ b, k b i = x) :
    ∃ a w, ∀ b, k b i = a + field w b :=
  ⟨x,fun _ ↦ 0,fun b ↦ by simp [field,h]⟩

theorem missing {n : ℕ} (h : n < s) (f : Fin n → Option (Fin s)) :
    ∃ i, index f i = 0 := by
  by_contra! hi
  have hm := (sum_le_sum (s := univ) (fun i _ ↦ Nat.one_le_iff_ne_zero.mpr (hi i))).trans
    (degree f)
  simp at hm
  omega

theorem cancel_word {n : ℕ} (h : n < s) (f : Fin n → Option (Fin s)) :
    ∑ b : Bits s, parity b * (∏ j, augment (digit ∘ b) 1 (f j)) = 0 := by
  obtain ⟨i,hi⟩ := missing h f
  simp only [word, mon, Function.comp_apply, parity]
  exact cancel (fun j b ↦ (digit b) ^ index f j) i (by simp [hi])

theorem cancel_monomial (k : Bits s → D → ℝ) (hk : Affine k)
    (ν : D → ℕ) (hn : (∑ i, ν i) < s) :
    ∑ b : Bits s, parity b * mon ν (k b) = 0 := by
  classical
  choose a w hw using hk
  let L := Σ i, Fin (ν i)
  let e := (Fintype.equivFin L).symm
  have hcard : Fintype.card L < s := by simpa [L,Fintype.card_sigma] using hn
  let c := fun j : Fin (Fintype.card L) ↦ augment (w (e j).1) (a (e j).1)
  have he (b : Bits s) : mon ν (k b) =
      ∏ j, ∑ i, c j i * augment (digit ∘ b) 1 i := by
    have hr (j : Fin (Fintype.card L)) : ∑ i, c j i * augment (digit ∘ b) 1 i =
        k b (e j).1 := by
      simp [Fintype.sum_option, c, augment, hw, field]
    simp only [hr]
    rw [e.prod_comp (fun z ↦ k b z.1)]
    simp [L, Fintype.prod_sigma, mon]
  simp only [he, Fintype.prod_sum (κ := fun _ ↦ Option (Fin s)), prod_mul_distrib, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun f _ ↦ ?_
  simp only [mul_left_comm (parity _) (∏ j, c j (f j)), ← mul_sum, cancel_word hcard f, mul_zero]

variable (e : C × (Bits s × J) ≃ T) (k : T → D → ℝ)
    (A : ℝ) (window : J → ℝ)

def pattern (A : ℝ) (window : J → ℝ) (_ : C) (p : Bits s × J) :=
  A * window p.2 * parity p.1

theorem vanish {r : ℕ} (hr : r < s)
    (hk : ∀ c y, Affine (fun b ↦ k (e (c,b,y)))) :
    Vanish e (pattern A window) k r := by
  intro c ν hν
  rw [Fintype.sum_prod_type, sum_comm]
  refine sum_eq_zero fun y _ ↦ ?_
  simp only [pattern, mul_assoc, ← mul_sum]
  rw [cancel_monomial (fun b ↦ k (e (c,b,y))) (hk c y) ν (hν.trans_lt hr)]
  simp

def tilted (z w : J → ℝ) := (∑ y, exp (z y) * w y) / ∑ y, exp (z y)

omit [Fintype D] in
theorem signal [Nonempty J] (score : T → ℝ) (a : C → ℝ) (z : J → ℝ) (w : Fin s → ℝ)
    (hs : ∀ c b y, score (e (c,b,y)) = a c + field w b + z y) :
    Signal e (pattern A window) score (A * tilted z window * ∏ i, tanh (w i)) := by
  intro c
  let h := ∑ b : Bits s, exp (field w b)
  let u := ∑ y, exp (z y)
  have hh : 0 < h := sum_pos (fun _ _ ↦ exp_pos _) univ_nonempty
  have hu : 0 < u := sum_pos (fun _ _ ↦ exp_pos _) univ_nonempty
  have he : cell e score c = exp (a c) * h * u := by
    simp only [cell, Fintype.sum_prod_type, hs, exp_add, ← mul_sum, ← sum_mul, h, u]
  have ht : ∑ b : Bits s, exp (field w b) * parity b = (∏ i, tanh (w i)) * h :=
    (div_eq_iff hh.ne').mp (tilt w)
  have hw : ∑ y, exp (z y) * window y = tilted z window * u :=
    (div_eq_iff hu.ne').mp rfl
  rw [he, Fintype.sum_prod_type]
  have hi (b : Bits s) (y : J) :
      exp (score (e (c,b,y))) * pattern A window c (b,y) =
        exp (a c) * A * (exp (field w b) * parity b) * (exp (z y)*window y) := by
    rw [hs, exp_add, exp_add, pattern]
    ring
  simp only [hi, ← mul_sum, ← sum_mul, ht, hw]
  ring

end CertifiedAttention.Hidden
