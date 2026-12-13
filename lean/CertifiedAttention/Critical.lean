module

public import CertifiedAttention.Resolution

/-!
# Selecting a hard resolution

Either the grid is smaller than one complete group of hidden bits, or
there is a complete dyadic layer whose signal dominates 2ε and whose
cardinality is a constant fraction of the target probe count.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Resolution
open Real

def fraction (d s p : ℕ) (c : ℝ) :=
  min ((2:ℝ)^(s*d))⁻¹ ((c/2)^((d:ℝ)/p) / 2^d)

theorem fraction_pos (d s p : ℕ) {c : ℝ} (hc : 0 < c) :
    0 < fraction d s p c := by unfold fraction; positivity

theorem grid_fraction (d s p G t : ℕ) {c ε : ℝ} (hc : 0 < c) (h : G ≤ s+t) :
    fraction d s p c * target d p ((2^G)^d) ε ≤ (2:ℝ)^(t*d) := by
  have hf := fraction_pos d s p hc
  refine (mul_le_mul_of_nonneg_left (min_le_left _ _) hf.le).trans ?_
  refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans ?_
  rw [inv_mul_le_iff₀ (by positivity), ← pow_add, ← Nat.add_mul]
  push_cast
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ h)

theorem accuracy_fraction (d s p t : ℕ) {c ε : ℝ} (n : ℕ) (hc : 0 < c) (he : 0 < ε)
    (ht : ((c/2)*ε⁻¹)^((p:ℝ)⁻¹) < (2:ℝ)^(t+1)) :
    fraction d s p c * target d p n ε ≤ (2:ℝ)^(t*d) := by
  have hf := fraction_pos d s p hc
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hf.le).trans ?_
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans ?_
  have h := pow_le_pow_left₀ (by positivity) ht.le d
  rw [root_pow d p (by positivity), Real.mul_rpow (by positivity) (by positivity),
      pow_succ, mul_pow, ← pow_mul] at h
  rwa [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]

theorem critical (d s p G : ℕ) (hp : p ≠ 0) {c ε : ℝ} (hc : 0 < c)
    (he : 0 < ε) (he' : ε ≤ c/2) :
    let W := fraction d s p c * target d p ((2^G)^d) ε
    W ≤ 1 ∨ ∃ t : ℕ, s+t ≤ G ∧ 2*ε ≤ c * scale t^p ∧ W ≤ (2:ℝ)^(t*d) := by
  dsimp only
  by_cases hg : G ≤ s
  · left
    simpa using grid_fraction d s p G 0 (ε:=ε) hc (by omega)
  let x := ((c/2)*ε⁻¹)^((p:ℝ)⁻¹)
  have hx : 1 ≤ x :=
    Real.one_le_rpow (by rw [← div_eq_mul_inv, one_le_div he]; exact he') (by positivity)
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near hx (by norm_num : (1:ℝ) < 2)
  let t := min (G-s) j
  have ht : t ≤ j := min_le_right _ _
  have ht' : t ≤ G-s := min_le_left _ _
  refine Or.inr ⟨t,by omega,?_,?_⟩
  · have h := pow_le_pow_left₀ (by positivity : 0 ≤ (2:ℝ)^t)
      ((pow_le_pow_right₀ (by norm_num) ht).trans hj) p
    unfold x at h
    rw [Real.rpow_inv_natCast_pow (by positivity) hp, ← div_eq_mul_inv,
      le_div_iff₀ he] at h
    rw [scale, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith
  · rcases le_total (G-s) j with h|h
    · exact grid_fraction d s p G t hc (by unfold t; omega)
    · rw [show t = j from min_eq_right h]
      exact accuracy_fraction d s p j _ hc he hj'

end CertifiedAttention.Resolution
