module

public import Mathlib

/-!
# Hidden signs on a midpoint grid

The leading binary digits are fair signs before the exponential tilt. These lemmas
formalize the cancellation, tilted signal, and final mass-count step in the probe bound.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Hidden
open Finset Real

variable {s : ℕ}
def digit (b : Bool) : ℝ := if b then 1 else -1

/-- Every factorized term omitting a digit cancels against parity. -/
theorem cancel (f : Fin s → Bool → ℝ) (i : Fin s) (hi : f i false = f i true) :
    ∑ b : Fin s → Bool, (∏ j, digit (b j)) * ∏ j, f j (b j) = 0 := by
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin s ↦ Bool) (fun j t ↦ digit t * f j t)]
  apply prod_eq_zero (mem_univ i)
  simp [digit, hi]

/-- A linear combination of terms, each missing its own digit, is still invisible. -/
theorem cancel_sum {T : Type*} [Fintype T] (c : T → ℝ)
    (f : T → Fin s → Bool → ℝ) (i : T → Fin s)
    (hi : ∀ t, f t (i t) false = f t (i t) true) :
    ∑ b : Fin s → Bool, (∏ j, digit (b j)) * (∑ t, c t * ∏ j, f t j (b j)) = 0 := by
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro t _
  simp only [mul_left_comm _ (c t), ← mul_sum, cancel (f t) (i t) (hi t), mul_zero]

/-- The expected parity under the tilt factors into the individual sign responses. -/
theorem tilt (w : Fin s → ℝ) :
    (∑ b : Fin s → Bool, exp (∑ j, w j * digit (b j)) * ∏ j, digit (b j)) /
      (∑ b : Fin s → Bool, exp (∑ j, w j * digit (b j))) = ∏ j, tanh (w j) := by
  simp only [exp_sum, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin s ↦ Bool)
        (fun j t ↦ exp (w j * digit t) * digit t),
      ← Fintype.prod_sum (κ := fun _ : Fin s ↦ Bool) (fun j t ↦ exp (w j * digit t)),
      ← prod_div_distrib]
  refine prod_congr rfl fun j _ ↦ ?_
  simp [digit, tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq]
  field_simp
  ring

/-- If a common answer approximates both flips, at least half of the mass is marked. -/
theorem marked_mass {a b answer H mass ε : ℝ}
    (hgap : a - b = 2 * H * (1 - mass)) (he : 0 < ε) (hH : 2 * ε ≤ H)
    (ha : |a - answer| ≤ ε) (hb : |b - answer| ≤ ε) :
    1 / 2 ≤ mass := by
  have h := (abs_sub_le a answer b)
  rw [abs_sub_comm answer b] at h
  have h' := (le_abs_self (a-b)).trans (h.trans (add_le_add ha hb))
  by_contra! hm
  nlinarith [mul_pos (show 0 < H by linarith) (sub_pos.mpr hm)]

/-- At most one cell can be marked per probe. -/
theorem probe_count {I : Type*} (marked : Finset I) (p : I → ℝ)
    {cap : ℝ} {k : ℕ} (hp : 0 < cap) (hu : ∀ i ∈ marked, p i ≤ cap)
    (hm : 1 / 2 ≤ ∑ i ∈ marked, p i) (hk : marked.card ≤ k) :
    1 / (2 * cap) ≤ (k : ℝ) := by
  have h := hm.trans (sum_le_sum hu)
  rw [Finset.sum_const, nsmul_eq_mul] at h
  have hn : (marked.card : ℝ) ≤ k := by exact_mod_cast hk
  rw [div_le_iff₀ (by positivity : 0 < 2 * cap)]
  linarith [mul_le_mul_of_nonneg_right hn hp.le]

end CertifiedAttention.Hidden
