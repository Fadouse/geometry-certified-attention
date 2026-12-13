module

public import CertifiedAttention.Sandwich

/-!
# The quartet objective versus the median formula

On a single leaf, the leading sign product is a feasible dual vector.
Equality holds precisely when its signs agree away from median ties.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Quartet
open Finset Real Hidden Oracle CertifiedAttention.Lattice
open CertifiedAttention.Symmetric (Median deviation risk)

variable {d m : ℕ}

def signs (x : Rows (d+2) (2*m)) := digit (bit (x 0)) * digit (bit (x 1))

theorem signs_abs (x : Rows (d+2) (2*m)) : |signs x| = 1 := by
  simp [signs,abs_mul,digit_abs]

theorem local_signal (u : ℝ) :
    Signal (localEquiv d m) (pattern 1 (fun _ ↦ 1)) (score u) (lower u) := by
  let a (z : Fixed d m) := u/√2 * ((mid z.1.1 + mid z.1.2)/2)
  have h (z : Fixed d m) (b : Bits 2) (y : Unit) :
      score u (localEquiv d m (z,b,y)) = a z + field (fun _ ↦ u/(2*√2)) b + 0 := by
    simp [localEquiv,score,inner,join,mid_pair,mid_bit,field,Fin.sum_univ_two,a]
    ring
  simpa [tilted,lower,Fin.prod_univ_two,sq] using
    signal (localEquiv d m) 1 (fun _ ↦ 1) (score u) a (fun _ ↦ 0) (fun _ ↦ u/(2*√2)) h

variable [NeZero m]

theorem signs_exp (u : ℝ) :
    (∑ x : Rows (d+2) (2*m), exp (score u x) * signs x) =
      (∑ x : Rows (d+2) (2*m), exp (score u x)) * lower u := by
  let e := localEquiv d m
  have he : assign e (pattern 1 (fun _ ↦ 1)) (Adaptive.plus _) = signs := by
    funext x
    obtain ⟨⟨z,b,y⟩,rfl⟩ := e.surjective x
    rw [assigned]
    change digit true * pattern 1 (fun _ ↦ 1) z (b,y) = signs (inner z b)
    simp [signs,inner,bit,join,pattern,parity,Fin.prod_univ_two,digit]
  have h := respond _ _ _ (local_signal (d:=d) (m:=m) u) (Adaptive.plus _)
  rw [he,Adaptive.response] at h
  simp only [Adaptive.plus,← sum_mul,normalized] at h
  have h' : 0 < total (fun x : Rows (d+2) (2*m) ↦ score u x) :=
    total_pos e _
  rw [dense, div_eq_iff h'.ne'] at h
  simpa [digit,total,mul_comm (lower u)] using h

theorem signs_zero : ∑ x : Rows (d+2) (2*m), signs x = 0 := by
  simpa [score,lower] using signs_exp (d:=d) (m:=m) 0

theorem signs_cosh (u b : ℝ) :
    (∑ x : Rows (d+2) (2*m), signs x * (cosh (score u x)-cosh b)) =
      (∑ x : Rows (d+2) (2*m), cosh (score u x)) * lower u := by
  have h (x : Rows (d+2) (2*m)) : cosh (score u x) =
      (exp (score u x) + exp (score (-u) x))/2 := by
    simp [cosh_eq,score,neg_div]
  have ht : lower (-u) = lower u := by rw [lower,lower,neg_div,tanh_neg,neg_sq]
  simp only [mul_sub,sum_sub_distrib,← sum_mul,signs_zero,zero_mul,sub_zero]
  simp only [h,mul_comm (signs _),div_mul_eq_mul_div,add_mul,sum_add_distrib,
    ← sum_div,signs_exp,ht]

theorem lower_risk (u b : ℝ) :
    lower u ≤ risk (T:=Rows (d+2) (2*m)) (score u) b := by
  have hp : 0 < ∑ i : Rows (d+2) (2*m), cosh (score u i) :=
    sum_pos (fun _ _ ↦ zero_lt_one.trans_le (one_le_cosh _)) univ_nonempty
  rw [risk,le_div_iff₀ hp,mul_comm,← signs_cosh u b]
  exact sum_le_sum fun i _ ↦ (le_abs_self _).trans_eq (by rw [abs_mul,signs_abs,one_mul])

omit [NeZero m] in
theorem median_min {T : Type*} [Fintype T] (x : T → ℝ) {b : ℝ} (hb : Median x b) (a : ℝ) :
    deviation x b ≤ deviation x a := by
  obtain ⟨w, hw,hz,he⟩ := Symmetric.witness x hb
  have h : deviation x b = ∑ i, w |x i| * (cosh (x i)-cosh a) := by
    simp only [deviation, ← he, mul_sub, sum_sub_distrib, ← sum_mul, hz, zero_mul]
  rw [h]
  refine sum_le_sum fun i _ ↦ (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hw _)

end CertifiedAttention.Quartet
