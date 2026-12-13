module

public import CertifiedAttention.Hidden
public import CertifiedAttention.Moments

/-!
# Independent fair signs

A single sign flip yields both the corner covariance in Section 2 and
the two moment identities for the randomized lower bound.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Signs
open Finset Real Hidden Node

variable {I : Type*} [Fintype I] [DecidableEq I]

def toggle (j : I) : Equiv.Perm (I → Bool) where
  toFun w i := if i = j then !(w i) else w i
  invFun w i := if i = j then !(w i) else w i
  left_inv w := by ext i; by_cases h : i = j <;> simp [h]
  right_inv w := by ext i; by_cases h : i = j <;> simp [h]

omit [Fintype I] in
@[simp] theorem here (j : I) (w : I → Bool) : digit (toggle j w j) = -digit (w j) := by
  simp [toggle,digit]
  cases w j <;> norm_num

omit [Fintype I] in
theorem there (i j : I) (h : i ≠ j) (w : I → Bool) :
    toggle j w i = w i := by simp [toggle,h]

theorem vanish (j : I) (f : (I → Bool) → ℝ) (h : ∀ w, f (toggle j w) = -f w) :
    ∑ w, f w = 0 := by
  have h' := Equiv.sum_comp (toggle j) f
  simp only [h,sum_neg_distrib] at h'
  linarith

theorem zero (j : I) : ∑ w : I → Bool, digit (w j) = 0 :=
  vanish j _ (here j)

theorem orthogonal (i j : I) (h : i ≠ j) :
    ∑ w : I → Bool, digit (w i) * digit (w j) = 0 := by
  apply vanish j
  intro w
  rw [there i j h,here,mul_neg]

theorem square (b : Bool) : digit b * digit b = 1 := by cases b <;> norm_num [digit]

def signed (a : I → ℝ) (b : ℝ) (s : Finset I) (w : I → Bool) :=
  b + ∑ i ∈ s, a i * digit (w i)

omit [Fintype I] in
theorem step (a : I → ℝ) (b : ℝ) {s : Finset I} {i : I} (h : i ∉ s) (w : I → Bool) :
    signed a b (insert i s) w = signed a b s w + a i * digit (w i) ∧
    signed a b (insert i s) (toggle i w) = signed a b s w - a i * digit (w i) := by
  have ht : ∑ j ∈ s, a j * digit (toggle i w j) = ∑ j ∈ s, a j * digit (w j) := by
    refine sum_congr rfl fun j hj ↦ ?_
    rw [there _ _ (by rintro rfl; contradiction)]
  simp only [signed,sum_insert h,ht,here]
  constructor <;> ring

theorem symmetrize (i : I) (f g : (I → Bool) → ℝ)
    (h : ∀ w, f w + f (toggle i w) = 2 * g w) : avg f = avg g := by
  have hh := sum_congr (s₁:=univ) rfl (fun w _ ↦ h w)
  rw [sum_add_distrib,Equiv.sum_comp (toggle i) f,← mul_sum] at hh
  unfold avg
  congr 1
  linarith

theorem moments (a : I → ℝ) (b : ℝ) (s : Finset I) :
    avg (fun w ↦ signed a b s w ^ 2) = b^2 + ∑ i ∈ s, a i ^ 2 ∧
    avg (fun w ↦ signed a b s w ^ 4) ≤ 3 * (b^2 + ∑ i ∈ s, a i ^ 2)^2 := by
  induction s using Finset.induction_on with
  | empty =>
    simp [signed,avg_const]
    nlinarith [sq_nonneg (b^2)]
  | @insert i s h ih =>
    have h₂ : avg (fun w ↦ signed a b (insert i s) w ^ 2) =
        avg (fun w ↦ signed a b s w ^ 2 + (a i)^2) := by
      apply symmetrize i
      intro w
      rw [(step a b h w).1,(step a b h w).2]
      cases w i <;> simp [digit] <;> ring
    have h₄ : avg (fun w ↦ signed a b (insert i s) w ^ 4) =
        avg (fun w ↦ signed a b s w ^ 4 + (6 * a i ^ 2) * signed a b s w ^ 2 + a i ^ 4) := by
      apply symmetrize i
      intro w
      rw [(step a b h w).1,(step a b h w).2]
      cases w i <;> simp [digit] <;> ring
    rw [h₂,h₄,sum_insert h,avg_add,avg_const,ih.1,avg_add,avg_add,avg_mul,ih.1,avg_const]
    constructor
    · ring
    · nlinarith only [ih.2,sq_nonneg (a i ^ 2)]

end CertifiedAttention.Signs
