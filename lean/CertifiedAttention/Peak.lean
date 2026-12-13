module

public import CertifiedAttention.Lattice

/-!
# The largest tilted midpoint weight

One geometric sum controls the mass of a touched cell in Theorem 6 and
Corollary 7. The two active coordinates in the latter contribute
independent factors.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Peak
open Finset Real Node Oracle CertifiedAttention.Lattice

variable {g d : ℕ} {x a : ℝ}

def ψ (x : ℝ) := (1 - exp (-(2*x))) / (2*x)

theorem pos (hx : 0 < x) : 0 < ψ x :=
  div_pos (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))) (by positivity)

theorem le_one (hx : 0 < x) : ψ x ≤ 1 := by
  rw [ψ,div_le_iff₀ (by positivity)]
  linarith [add_one_le_exp (-(2*x))]

variable [NeZero g]

theorem geometric (g : ℕ) [NeZero g] (x : ℝ) :
    (∑ i : Fin g, exp (x * mid i)) * (1-exp (-(2*x/g))) =
      exp (x-x/g) * (1-exp (-(2*x))) := by
  have hg : 0 < (g:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne g)
  let w (i : ℕ) := exp (x * ((2*(i:ℝ) + 1 - g) / g))
  let F (i : ℕ) := exp (x * ((2*(i:ℝ) - 1 - g) / g))
  have hs (i : ℕ) : w i * (1-exp (-(2*x/g))) = F (i+1) - F i := by
    unfold w F
    rw [mul_sub,mul_one,← exp_add]
    push_cast
    congr 2 <;> field_simp <;> ring
  change (∑ i : Fin g, w i.val) * _ = _
  rw [Fin.sum_univ_eq_sum_range w,sum_mul]
  simp only [hs,sum_range_sub]
  rw [mul_sub,mul_one,← exp_add]
  unfold F
  congr 2 <;> push_cast <;> field_simp <;> ring

theorem axis (hx : 0 < x) : Spread (fun i : Fin g ↦ x * mid i) (ψ x) := by
  have hg : 0 < (g:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne g)
  let Z := ∑ i : Fin g, exp (x * mid i)
  have hZ : 0 ≤ Z := sum_nonneg fun _ _ ↦ (exp_pos _).le
  have h := mul_le_mul_of_nonneg_left
    (show 1-exp (-(2*x/g)) ≤ 2*x/g by linarith [add_one_le_exp (-(2*x/g))]) hZ
  rw [show Z * (1-exp (-(2*x/g))) = _ from geometric g x] at h
  intro i
  have hi : (i.val:ℝ)+1 ≤ g := by exact_mod_cast i.isLt
  have hm : mid i ≤ 1-1/(g:ℝ) := by
    rw [mid,Grid.coord]
    field_simp
    linarith
  have he := exp_le_exp.mpr (show x * mid i ≤ x-x/g by
    simpa only [mul_sub,mul_one,← mul_div_assoc] using mul_le_mul_of_nonneg_left hm hx.le)
  refine (mul_le_mul_of_nonneg_left he (pos hx).le).trans ?_
  rw [Fintype.card_fin]
  change ψ x * exp (x-x/g) ≤ Z / g
  rw [ψ]
  field_simp at h ⊢
  linarith

theorem extend {s : Rows d g → ℝ} (hx : 0 < x) (ha : 0 ≤ a) (hs : Spread s a) :
    Spread (fun i : Rows (d+1) g ↦ x * mid (i 0) + s (fun j ↦ i j.succ)) (ψ x * a) := by
  intro i
  let z (i : Fin g) := exp (x * mid i)
  let y (j : Rows d g) := exp (s j)
  have h : (ψ x * z (i 0)) * (a * y (fun j ↦ i j.succ)) ≤ avg z * avg y :=
    mul_le_mul (axis hx (i 0)) (hs _) (mul_nonneg ha (exp_pos _).le)
      (avg_nonneg fun _ ↦ (exp_pos _).le)
  change (ψ x * a) * exp _ ≤ avg (fun k : Rows (d+1) g ↦ exp (x * mid (k 0) + s _))
  rw [← Grid.avg_equiv (Fin.consEquiv (fun _ : Fin (d+1) ↦ Fin g)),Grid.avg_product]
  simp only [Fin.consEquiv,Equiv.coe_fn_mk,Fin.cons_zero,Fin.cons_succ,exp_add,avg_mul]
  simp only [mul_comm _ (avg y), y,z] at h
  convert h using 1
  · ring
  · simp only [avg,← sum_mul]
    ring

theorem axial (hx : 0 < x) :
    Spread (fun i : Rows (d+1) g ↦ x * mid (i 0)) (ψ x) := by
  have h : Spread (fun _ : Rows d g ↦ (0:ℝ)) 1 := by
    intro i
    change 1 * exp 0 ≤ avg (fun _ : Rows d g ↦ exp 0)
    simp [avg_const]
  simpa using extend hx zero_le_one h

theorem diagonal (hx : 0 < x) :
    Spread (fun i : Rows (d+2) g ↦ x * (mid (i 0) + mid (i 1))) (ψ x ^ 2) := by
  simpa [sq,mul_add] using extend hx (pos hx).le (axial (d:=d) (g:=g) hx)

end CertifiedAttention.Peak
