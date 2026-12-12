module

public import CertifiedAttention.Grid
public import CertifiedAttention.NodeBounds

/-!
# Theorem 12(b.iv) · Eqs. (29)–(30)

A score-reversing permutation `r` gives a chi lower bound on any symmetric finite node. For
the value spread, `p` is a vector of balanced signs and `e` is the common unit direction.
-/

@[expose] public section
noncomputable section
namespace CertifiedAttention.Grid
open Finset Real Node Values
variable {J : Type*} [Fintype J]

/-- Theorem 12(b.iv), Eq. (30). Reflection replaces each exponential mean by the corresponding cosh
mean. -/
theorem cosh_mean (x : J → ℝ) (r : Equiv.Perm J) (h : ∀ i, x (r i) = -x i) :
    avg (fun i ↦ cosh (x i)) = avg (boltz x) := by
  have hr := avg_equiv r (boltz x)
  simp only [boltz, h] at hr
  have he (i : J) : cosh (x i) = (2 : ℝ)⁻¹ * (exp (x i) + exp (-x i)) := by
    rw [cosh_eq]; ring
  simp only [he, avg_mul, avg_add, hr]
  unfold boltz
  ring

/-- Theorem 12(b.iv), Eq. (30). Truncate the variance lower bound at one. -/
theorem min_fraction {t : ℝ} (ht : 0 ≤ t) :
    min t 1 / 2 ≤ 1 - 1 / (1 + t / 2) ^ 2 := by
  have hp : 0 < (1 + t / 2) ^ 2 := by positivity
  rw [le_sub_comm, div_le_iff₀ hp]
  rcases le_total t 1 with h | h
  · rw [min_eq_left h]
    linarith [pow_le_pow_of_le_one ht h (show 1 ≤ 2 by norm_num),
      pow_le_pow_of_le_one ht h (show 1 ≤ 3 by norm_num)]
  · rw [min_eq_right h]; nlinarith

variable [Nonempty J]

/-- Theorem 12(b.iv), Eq. (30). The double-angle formula bounds chi squared for any symmetric finite
law. -/
theorem symmetric_chi_sq (x : J → ℝ) (r : Equiv.Perm J) (h : ∀ i, x (r i) = -x i) :
    1 - 1 / (1 + rms x ^ 2 / 2) ^ 2 ≤ cv (boltz x) ^ 2 := by
  have hc : 1 + rms x ^ 2 / 2 ≤ avg (boltz x) := by
    have ht := avg_mono (fun i ↦ Small.cosh_lower (x i))
    simp only [avg_add, avg_const, div_eq_inv_mul, avg_mul, cosh_mean x r h] at ht
    rw [rms_sq, div_eq_inv_mul]; exact ht
  have hm : 2 * avg (boltz x) ^ 2 - 1 ≤ avg (fun i ↦ boltz x i ^ 2) := by
    have he (i : J) : cosh (2 * x i) = 2 * cosh (x i) ^ 2 - 1 := by
      rw [cosh_two_mul, sinh_sq]; ring
    have hg := cosh_mean (fun i ↦ 2 * x i) r (fun i ↦ by rw [h, mul_neg])
    simp only [he, avg_sub, avg_mul, avg_const] at hg
    rw [boltz_sq, exp_kappa, ← hg, ← cosh_mean x r h]
    linarith [variance_nonneg (fun i ↦ cosh (x i))]
  have hp := boltz_pos x
  have hd : 0 < avg (boltz x) ^ 2 := by positivity
  calc
    _ ≤ 1 - 1 / avg (boltz x) ^ 2 := sub_le_sub_left (one_div_le_one_div_of_le
      (by positivity) (pow_le_pow_left₀ (by positivity) hc 2)) _
    _ ≤ _ := by
      rw [cv_sq hp]
      field_simp
      linarith

/-- Theorem 12(b.iv), Eq. (30). A symmetric leaf has chi at least `min(σ, 1)/√2`. -/
theorem symmetric_chi (x : J → ℝ) (r : Equiv.Perm J) (h : ∀ i, x (r i) = -x i) :
    min (rms x) 1 / √2 ≤ cv (boltz x) := by
  have hh := (min_fraction (sq_nonneg (rms x))).trans (symmetric_chi_sq x r h)
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  rw [div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hp : 0 ≤ rms x := sqrt_nonneg _
  rcases le_total (rms x) 1 with hx | hx
  · rw [min_eq_left hx]
    rwa [min_eq_left (by nlinarith : rms x ^ 2 ≤ 1)] at hh
  · rw [min_eq_right hx, one_pow]
    rwa [min_eq_right (by nlinarith : 1 ≤ rms x ^ 2)] at hh

omit [Nonempty J] in
/-- Theorem 12(b.iv), Eq. (30). Apply the symmetric-law bound to the explicit lattice reflection. -/
theorem lattice_chi {a d : ℕ} [NeZero a] (q : Fin d → ℝ) :
    min (rms (score (a := a) q)) 1 / √2 ≤ cv (boltz (score (a := a) q)) :=
  symmetric_chi _ (flip d a) (score_flip q)

/-- Theorem 12(b.iv), Eqs. (29)–(30). Exact spectral spread for balanced collinear signs. The sign
vector is a maximizing vector, so replacing a Frobenius norm by an operator norm here costs nothing. -/
theorem signed_spread {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : Weights J →L[ℝ] E) (e : E) (p : J → ℝ) {M : ℝ} (hm : 0 ≤ M) (he : ‖e‖ = 1)
    (hp : ∀ j, |p j| = 1) (hb : ∑ j, p j = 0)
    (hr : ∀ j, row R j = (p j * M) • e) : sigma R = M := by
  have hc : ∑ j, row R j = 0 := by
    simp only [hr, ← sum_smul, ← sum_mul, hb, zero_mul, zero_smul]
  have hsq (i : J) : p i ^ 2 = 1 := by rw [← sq_abs, hp, one_pow]
  have hv : response R p = M • e := by
    rw [response_sum]
    have hv' (j : J) : p j • row R j = M • e := by
      rw [hr, smul_smul, ← mul_assoc, ← sq, hsq, one_mul]
    simp only [hv', sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀
      (by positivity : (Fintype.card J : ℝ) ≠ 0)]
  have hnorm : rms p = 1 := by simp only [rms, hsq, avg_const, sqrt_one]
  refine le_antisymm (sigma_bounded R hc 0 hm ?_) ?_
  · intro i; simp [hr, norm_smul, hp, abs_of_nonneg hm, he]
  · have h := response_bound R p
    rwa [hnorm, hv, norm_smul_of_nonneg hm, he, mul_one, mul_one] at h

end CertifiedAttention.Grid
