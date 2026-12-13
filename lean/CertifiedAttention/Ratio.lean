module

public import CertifiedAttention.Sampling

/-!
# A ratio from two sample means on the same draws

The true denominator is at least one. Clipping the observed denominator
there preserves this lower bound without increasing its absolute error.
The numerator and denominator may be dependent.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Random
open Finset

variable {I : Type} [Fintype I] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M u z ε δ B C : ℝ} {n : ℕ}

def ratio (a : E) (b : ℝ) := (max 1 b)⁻¹ • a

theorem ratio_step (o a : E) (ho : ‖o‖ ≤ M) (hz : 1 ≤ z) (u : ℝ) :
    ‖o - ratio a u‖^2 ≤ 2 * ‖z • o - a‖^2 + 2 * M^2 * ‖z - u‖^2 := by
  let w := max 1 u
  have hw : 1 ≤ w := le_max_left _ _
  have hw' : 0 < w := by linarith
  have hm := (norm_nonneg _).trans ho
  have hclip : |w-z| ≤ |z-u| := by
    unfold w
    rcases le_total 1 u with h | h
    · rw [max_eq_right h, abs_sub_comm]
    rw [max_eq_left h,abs_of_nonpos (by linarith : 1-z ≤ 0),
      abs_of_nonneg (by linarith : 0 ≤ z-u)]
    linarith
  have h : ‖o - ratio a u‖ ≤ ‖z • o - a‖ + M * ‖z-u‖ := by
    calc
      _ ≤ w * ‖o - ratio a u‖ := le_mul_of_one_le_left (norm_nonneg _) hw
      _ = ‖(z • o - a) + (w-z) • o‖ := by
        rw [← norm_smul_of_nonneg hw'.le,smul_sub,ratio,smul_inv_smul₀ hw'.ne',sub_smul]
        congr 1
        abel
      _ ≤ _ := by
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_comm M]
        exact mul_le_mul hclip ho (norm_nonneg _) (abs_nonneg _)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by
    nlinarith [sq_nonneg (‖z • o - a‖ - M * ‖z-u‖)])

theorem ratio_mse (p : I → ℝ) (hp : ∑ i, p i = 1) (hw : ∀ i, 0 ≤ p i) (hn : 0 < n)
    (o a : E) (b : ℝ) (v : I → E) (d : I → ℝ) (ho : ‖o‖ ≤ M) (hz : 1 ≤ z)
    (ha : a + center p v = z • o) (hb : b + center p d = z)
    (hv : ∀ i, ‖v i‖ ≤ B) (hd : ∀ i, ‖d i‖ ≤ C) :
    (n:ℝ) * ∑ t : Fin n → I, law p t * ‖o - ratio (a + sample v t) (b + sample d t)‖^2
      ≤ 2 * B^2 + 2 * M^2 * C^2 := by
  have step (t : Fin n → I) := ratio_step o (a + sample v t) ho hz (b + sample d t)
  have h (t : Fin n → I) :
      ‖o - ratio (a + sample v t) (b + sample d t)‖^2 ≤
        2 * ‖center p v - sample v t‖^2 + 2 * M^2 * ‖center p d - sample d t‖^2 := by
    refine (step t).trans_eq ?_
    rw [← ha,← hb,add_sub_add_left_eq_sub,add_sub_add_left_eq_sub]
  have hi := sum_le_sum (s:=univ) fun t _ ↦ mul_le_mul_of_nonneg_left (h t)
    (show 0 ≤ law p t from prod_nonneg fun _ _ ↦ hw _)
  simp only [mul_add,mul_left_comm (law p _) (2:ℝ),mul_left_comm (law p _) (2*M^2),
    sum_add_distrib,← mul_sum] at hi
  refine (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)).trans ?_
  rw [mul_add, mul_left_comm (n:ℝ) 2,mul_left_comm (n:ℝ) (2*M^2)]
  exact add_le_add (mul_le_mul_of_nonneg_left (mse p hp hn hw v hv) (by norm_num))
    (mul_le_mul_of_nonneg_left (mse p hp hn hw d hd) (by positivity))

end CertifiedAttention.Random
