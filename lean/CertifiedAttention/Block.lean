module

public import CertifiedAttention.Frontier
public import CertifiedAttention.Moments

/-!
# Cells of arbitrary size

An index type represents a cell with its uniform law. The values can lie in any
real normed space. A scalar score may already include a head scaling or a bias.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Block
open Finset Real Node

variable {J E : Type*} [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E]

def mean (v : J → E) : E := (Fintype.card J : ℝ)⁻¹ • ∑ i, v i
def dev (s : J → ℝ) (i : J) := s i - avg s
def z (s : J → ℝ) := avg (fun i ↦ exp (dev s i))
def offset (s : J → ℝ) := (Fintype.card J : ℝ) * exp (avg s)
def weighted (x : J → ℝ) (v : J → E) := mean (fun i ↦ x i • v i)
def response (P : ℝ → ℝ) (s : J → ℝ) (v : J → E) :=
  weighted (fun i ↦ P (dev s i)) (fun i ↦ v i - mean v)
def linear (x : ℝ) := 1 + x

theorem mean_add (f g : J → E) :
    mean (fun i ↦ f i + g i) = mean f + mean g := by
  simp only [mean, sum_add_distrib, smul_add]

theorem mean_sub (f g : J → E) :
    mean (fun i ↦ f i - g i) = mean f - mean g := by
  simp only [mean, sum_sub_distrib, smul_sub]

theorem mean_smul (x : J → ℝ) (b : E) :
    mean (fun i ↦ x i • b) = avg x • b := by
  rw [mean, ← sum_smul, smul_smul, avg, div_eq_inv_mul]

theorem norm_mean (v : J → E) : ‖mean v‖ ≤ avg (fun i ↦ ‖v i‖) := by
  rw [mean, norm_smul_of_nonneg (by positivity), avg, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

theorem weighted_sub (x : J → ℝ) (v : J → E) (b : E) :
    weighted x (fun i ↦ v i - b) = weighted x v - avg x • b := by
  simp only [weighted, smul_sub, mean_sub, mean_smul]

variable [Nonempty J]

theorem avg_dev (s : J → ℝ) : avg (dev s) = 0 := by
  have hc : (Fintype.card J : ℝ) ≠ 0 := by positivity
  simp only [dev, avg, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

theorem sum_dev (s : J → ℝ) : ∑ i, dev s i = 0 :=
  (div_eq_zero_iff.mp (avg_dev s)).resolve_right (by positivity)

theorem mean_const (v : E) : mean (fun _ : J ↦ v) = v := by
  simp only [mean, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ]
  exact inv_smul_smul₀ (by positivity) _

theorem mean_le (v : J → E) {M : ℝ} (hv : ∀ i, ‖v i‖ ≤ M) : ‖mean v‖ ≤ M :=
  (norm_mean v).trans ((avg_mono hv).trans_eq (avg_const M))

theorem mean_diameter (v : J → E) {M : ℝ} (hv : ∀ i j, ‖v i - v j‖ ≤ M) (i : J) :
    ‖v i - mean v‖ ≤ M := by
  simpa only [mean_sub, mean_const] using mean_le (fun j ↦ v i - v j) (hv i)

theorem avg_linear (s : J → ℝ) : avg (fun i ↦ linear (dev s i)) = 1 := by
  simp only [linear, avg_add, avg_const, avg_dev, add_zero]

theorem z_ge_one (s : J → ℝ) : 1 ≤ z s := by
  rw [← avg_linear s]
  exact avg_mono fun i ↦ by simpa [linear, add_comm] using add_one_le_exp (dev s i)

theorem offset_pos (s : J → ℝ) : 0 < offset s := by unfold offset; positivity

omit [Nonempty J] in
theorem shift_exp (s : J → ℝ) (i : J) :
    exp (avg s) * exp (dev s i) = exp (s i) := by
  rw [← exp_add, dev, add_sub_cancel]

theorem offset_avg (s x : J → ℝ) :
    offset s * avg x = exp (avg s) * ∑ i, x i := by
  have hc : (Fintype.card J : ℝ) ≠ 0 := by positivity
  unfold offset avg
  field_simp

theorem offset_mean (s : J → ℝ) (v : J → E) :
    offset s • mean v = exp (avg s) • ∑ i, v i := by
  rw [offset, mean, smul_smul]
  congr 1
  have hc : (Fintype.card J : ℝ) ≠ 0 := by positivity
  field_simp

theorem mass (s : J → ℝ) : offset s * z s = ∑ i, exp (s i) := by
  rw [z, offset_avg, mul_sum]
  exact sum_congr rfl fun i _ ↦ shift_exp s i

theorem numerator (s : J → ℝ) (v : J → E) :
    offset s • weighted (fun i ↦ exp (dev s i)) v = ∑ i, exp (s i) • v i := by
  rw [weighted, offset_mean, smul_sum]
  simp only [smul_smul, shift_exp]

theorem affine_response (s : J → ℝ) (v : J → E) :
    weighted (fun i ↦ linear (dev s i)) v = mean v + response id s v := by
  rw [response, weighted_sub]
  simp only [id_eq, avg_dev, zero_smul, sub_zero]
  simp only [weighted, linear, add_smul, one_smul, mean_add]

theorem response_linear (s : J → ℝ) (v : J → E) :
    response linear s v = response id s v := by
  rw [response, weighted_sub, avg_linear, affine_response, one_smul, add_sub_cancel_left]

theorem linear_gap (s : J → ℝ) :
    avg (fun i ↦ |exp (dev s i) - linear (dev s i)|) = z s - 1 := by
  have h (i : J) : 0 ≤ exp (dev s i) - linear (dev s i) :=
    sub_nonneg.mpr (by simpa [linear, add_comm] using add_one_le_exp (dev s i))
  simp only [abs_of_nonneg (h _)]
  conv => rhs; rw [← avg_linear s]
  rw [z, avg, sum_sub_distrib, sub_div]
  rfl

/-- Norm of the local weighted Taylor residual from its scalar mean absolute error. -/
theorem local_error (P : ℝ → ℝ) (s : J → ℝ) (v : J → E) {R b : ℝ}
    (hv : ∀ i, ‖v i - mean v‖ ≤ R)
    (hp : avg (fun i ↦ |exp (dev s i) - P (dev s i)|) ≤ b) :
    ‖weighted (fun i ↦ exp (dev s i)) v - z s • mean v - response P s v‖ ≤ R * b := by
  have hR : 0 ≤ R := (norm_nonneg _).trans (hv (Classical.arbitrary J))
  rw [z, ← weighted_sub, response, weighted, weighted, ← mean_sub]
  refine (norm_mean _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp hR)
  rw [← avg_mul]
  refine avg_mono fun i ↦ ?_
  rw [← sub_smul, norm_smul, norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (hv i) (abs_nonneg _)

end CertifiedAttention.Block
