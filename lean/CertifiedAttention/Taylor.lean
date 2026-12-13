module

public import CertifiedAttention.Block

/-!
# Local polynomial approximation for an arbitrary degree

The bound uses the full exponential series and holds for every score radius.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Taylor
open Real Finset Node Block

def poly (r : ℕ) (x : ℝ) := ∑ i ∈ range (r + 1), x^i / i.factorial
def rem (r : ℕ) (θ : ℝ) := exp θ * θ^(r + 1) / (r + 1).factorial

theorem rem_nonneg (r : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) : 0 ≤ rem r θ := by
  unfold rem
  positivity

theorem tail (x : ℝ) (k : ℕ) :
    HasSum (fun i : ℕ ↦ x^(i+k) / ((i+k).factorial : ℝ))
      (exp x - ∑ i ∈ range k, x^i / (i.factorial : ℝ)) := by
  rw [hasSum_nat_add_iff' (f := fun i : ℕ ↦ x^i / (i.factorial : ℝ))]
  exact Real.exp_eq_exp_ℝ.symm ▸ NormedSpace.expSeries_div_hasSum_exp x

theorem error (r : ℕ) {x θ : ℝ} (hx : |x| ≤ θ) : |exp x - poly r x| ≤ rem r θ := by
  have hθ := (abs_nonneg x).trans hx
  have h : HasSum (fun i : ℕ ↦ θ^i / (i.factorial : ℝ)) (exp θ) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp θ
  rw [rem, mul_div_assoc, ← Real.norm_eq_abs]
  refine (tail x (r+1)).norm_le_of_bounded (h.mul_right _) ?_
  intro i
  have hfac : (i.factorial : ℝ) * (r+1).factorial ≤ ((i+(r+1)).factorial : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add i (r+1))
  simp only [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast, div_mul_div_comm, ← pow_add]
  exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) hx _) (by positivity) hfac

variable {J : Type*} [Fintype J] [Nonempty J]
def approx (r : ℕ) (s : J → ℝ) := avg (fun i ↦ poly r (dev s i))
def lower (r : ℕ) (θ : ℝ) (s : J → ℝ) := max 1 (approx (r+1) s - rem (r+1) θ)
def upper (r : ℕ) (θ : ℝ) (s : J → ℝ) := approx (r+1) s + rem (r+1) θ

theorem average_error (s : J → ℝ) (r : ℕ) {θ : ℝ} (hs : ∀ j, |dev s j| ≤ θ) :
    avg (fun j ↦ |exp (dev s j) - poly r (dev s j)|) ≤ rem r θ :=
  (avg_mono (fun j ↦ error r (hs j))).trans_eq (avg_const _)

theorem bracket (s : J → ℝ) (r : ℕ) {θ : ℝ} (hs : ∀ j, |dev s j| ≤ θ) :
    1 ≤ lower r θ s ∧ lower r θ s ≤ z s ∧ z s ≤ upper r θ s ∧
    upper r θ s - lower r θ s ≤ 2 * rem (r+1) θ := by
  have h : |z s - approx (r+1) s| ≤ rem (r+1) θ := by
    refine le_trans ?_ (average_error s (r+1) hs)
    unfold z approx avg
    rw [← sub_div, ← sum_sub_distrib, abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)
  rw [abs_le] at h
  unfold lower upper
  refine ⟨le_max_left _ _, max_le (z_ge_one s) (by linarith), by linarith, ?_⟩
  linarith [le_max_right (1 : ℝ) (approx (r+1) s - rem (r+1) θ)]

end CertifiedAttention.Taylor
