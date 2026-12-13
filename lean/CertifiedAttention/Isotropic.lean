module

public import CertifiedAttention.SymmetricRisk
public import CertifiedAttention.Bennett
public import CertifiedAttention.Risk

/-!
# Isotropic symmetric blocks

A symmetrized integral remainder is monotone in the absolute argument.
This avoids division by the squared score, including at zero.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Symmetric
open Finset Real Bennett

def psi (x : ℝ) := (phi x + phi (-x)) / 2

theorem cosh_remainder (x : ℝ) : cosh x - 1 = x^2 * psi x := by
  rw [cosh_eq, psi, exp_remainder x, exp_remainder (-x)]
  ring

theorem psi_mono {x θ : ℝ} (h : |x| ≤ θ) : psi x ≤ psi θ := by
  let f := fun (a t : ℝ) ↦ (1-t) * exp (t*a)
  have hi (a : ℝ) : IntervalIntegrable (f a) MeasureTheory.volume 0 1 :=
    Continuous.intervalIntegrable (by unfold f; fun_prop) _ _
  have he (a : ℝ) : phi a + phi (-a) = ∫ t in (0:ℝ)..1, (f a t + f (-a) t) :=
    (intervalIntegral.integral_add (hi a) (hi (-a))).symm
  rw [psi, psi, he, he]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply intervalIntegral.integral_mono_on zero_le_one ((hi x).add (hi _)) ((hi θ).add (hi _))
  intro t ht
  dsimp only [f]
  rw [← mul_add, ← mul_add, mul_neg, mul_neg]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ht.2)
  have hh := cosh_le_cosh.mpr (show |t*x| ≤ |t*θ| by
    rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left
      (h.trans (le_abs_self _)) (abs_nonneg _))
  rw [cosh_eq, cosh_eq] at hh
  linarith

variable {T : Type*} [Fintype T] (x : T → ℝ)

theorem deviation_bound {m : ℝ} (hm : Median x m) :
    deviation x m ≤ ∑ i, (cosh (x i) - 1) := by
  obtain ⟨w, hw, hz, he⟩ := witness x hm
  have h : deviation x m = ∑ i, w |x i| * (cosh (x i) - 1) := by
    simp only [deviation, ← he, mul_sub, sum_sub_distrib, ← sum_mul, hz, zero_mul]
  rw [h]
  exact sum_le_sum fun i _ ↦ mul_le_of_le_one_left (sub_nonneg.mpr (one_le_cosh _))
    ((le_abs_self _).trans (hw _))

def axisBound (d : ℕ) (θ : ℝ) := (cosh θ - 1) / (d + cosh θ - 1)

theorem isotropic [Nonempty T] {d : ℕ} (hd : 0 < d) {m θ : ℝ}
    (hm : Median x m) (hx : ∀ i, |x i| ≤ θ)
    (hv : d * (∑ i, x i ^ 2) ≤ (Fintype.card T : ℝ) * θ^2) :
    risk x m ≤ axisBound d θ := by
  have hp : 0 ≤ psi θ := div_nonneg (add_nonneg (phi_nonneg _) (phi_nonneg _)) (by norm_num)
  have hu : (d:ℝ) * (∑ i, (cosh (x i) - 1)) ≤
      (Fintype.card T : ℝ) * (cosh θ - 1) := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right hv hp).trans_eq (by
      rw [cosh_remainder, mul_assoc]))
    rw [mul_assoc, sum_mul]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ ?_) (by positivity)
    rw [cosh_remainder]
    exact mul_le_mul_of_nonneg_left (psi_mono (hx i)) (sq_nonneg _)
  have hz : 0 < ∑ i, cosh (x i) :=
    sum_pos (fun i _ ↦ zero_lt_one.trans_le (one_le_cosh _)) univ_nonempty
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hdθ : 0 < (d:ℝ) + cosh θ - 1 := by linarith [one_le_cosh θ]
  rw [risk, axisBound, div_le_div_iff₀ hz hdθ]
  refine (mul_le_mul_of_nonneg_right (deviation_bound x hm) hdθ.le).trans ?_
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] at hu ⊢
  linarith

variable {d : ℕ} (k : T → Fin d → ℝ) (q : Fin d → ℝ)

def Isotropic (k : T → Fin d → ℝ) (ρ : ℝ) :=
  ∀ a b, (d:ℝ) * (∑ i, k i a * k i b) = if a = b then (Fintype.card T:ℝ) * ρ^2 else 0

theorem score_moment {ρ : ℝ} (hk : Isotropic k ρ) :
    (d:ℝ) * (∑ i, score k q i ^ 2) =
    (Fintype.card T : ℝ) * (ρ*√(∑ j, q j^2))^2 := by
  have h (i : T) : score k q i ^ 2 = ∑ a, ∑ b, k i a * k i b * (q a * q b) := by
    rw [← Risk.expansion, show score k q i = q ⬝ᵥ k i from rfl, dotProduct_comm]
  simp only [h]
  rw [sum_comm, mul_sum, mul_pow, sq_sqrt (by positivity), ← mul_assoc, mul_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [sum_comm, mul_sum]
  have he (b : Fin d) : (d:ℝ) * (∑ i, k i a * k i b * (q a * q b)) =
      (if a = b then (Fintype.card T:ℝ) * ρ^2 else 0) * (q a * q b) := by
    rw [← Finset.sum_mul, ← mul_assoc, hk]
  simp only [he]
  simp [sq, mul_assoc]

theorem key_bound [Nonempty T] (hd : 0 < d) {ρ m : ℝ} (hp : 0 ≤ ρ)
    (hr : ∀ i, ∑ j, k i j ^ 2 ≤ ρ^2) (hk : Isotropic k ρ) (hm : Median (score k q) m) :
    risk (score k q) m ≤ axisBound d (ρ * √(∑ j, q j ^ 2)) := by
  apply isotropic _ hd hm _ (score_moment k q hk).le
  intro i
  rw [← sqrt_sq_eq_abs]
  refine (sqrt_le_sqrt (sum_mul_sq_le_sq_mul_sq univ q (k i))).trans ?_
  rw [Real.sqrt_mul (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right ((sqrt_le_sqrt (hr i)).trans_eq (sqrt_sq hp)) (by positivity)

end CertifiedAttention.Symmetric
