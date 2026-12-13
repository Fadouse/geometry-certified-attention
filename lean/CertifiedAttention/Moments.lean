module

public import CertifiedAttention.Bennett

@[expose] public section
noncomputable section
namespace CertifiedAttention.Small
open Real Bennett
variable {θ : ℝ}

/-- Control the first-order exponential remainder by a quadratic. -/
theorem remainder {x : ℝ} (hx : |x| ≤ θ) (h1 : θ ≤ 1) :
    0 ≤ exp x - 1 - x ∧ exp x - 1 - x ≤ 0.7183 * θ ^ 2 := by
  have hp : phi 1 ≤ 0.7183 := by
    have he := exp_remainder 1
    norm_num at he
    linarith [Real.exp_one_lt_d9]
  have hx2 : x ^ 2 ≤ θ ^ 2 := by simpa using pow_le_pow_left₀ (abs_nonneg x) hx 2
  constructor
  · linarith [add_one_le_exp x]
  · have he := mul_le_mul hx2 ((phi_mono ((le_abs_self x).trans (hx.trans h1))).trans hp)
      (phi_nonneg x) (sq_nonneg θ)
    linarith [exp_remainder x]

end CertifiedAttention.Small

namespace CertifiedAttention.Node
open Finset Real
variable {J : Type*} [Fintype J]

def avg (x : J → ℝ) := (∑ i, x i) / Fintype.card J

def rms (x : J → ℝ) := √(avg fun i ↦ x i ^ 2)

def boltz (x : J → ℝ) (i : J) := exp (x i)

def kappa (x : J → ℝ) := log (avg (boltz x))

/-- Pointwise inequalities pass to the uniform average. -/
theorem avg_mono {x y : J → ℝ} (h : ∀ i, x i ≤ y i) : avg x ≤ avg y :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ ↦ h i) (by positivity)

theorem avg_nonneg {x : J → ℝ} (h : ∀ i, 0 ≤ x i) : 0 ≤ avg x :=
  div_nonneg (sum_nonneg (fun i _ ↦ h i)) (by positivity)

/-- Split the constant, linear and remainder contributions by additivity. -/
theorem avg_add (x y : J → ℝ) : avg (fun i ↦ x i + y i) = avg x + avg y := by
  rw [avg, sum_add_distrib, add_div]; rfl

/-- A common scalar factors out of the uniform average. -/
theorem avg_mul (a : ℝ) (x : J → ℝ) : avg (fun i ↦ a * x i) = a * avg x := by
  rw [avg, ← mul_sum, mul_div_assoc]; rfl

/-- The square of RMS is the second moment. -/
theorem rms_sq (x : J → ℝ) : rms x ^ 2 = avg (fun i ↦ x i ^ 2) :=
  sq_sqrt (avg_nonneg (fun _ ↦ sq_nonneg _))

variable [Nonempty J]

/-- A nonempty block preserves a constant under averaging. -/
theorem avg_const (c : ℝ) : avg (fun _ : J ↦ c) = c := by
  simp [avg, Fintype.card_ne_zero]

/-- The average unnormalized weight is positive. -/
theorem boltz_pos (x : J → ℝ) : 0 < avg (boltz x) :=
  div_pos (sum_pos (fun _ _ ↦ exp_pos _) univ_nonempty) (by positivity)

end CertifiedAttention.Node
