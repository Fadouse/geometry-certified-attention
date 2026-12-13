module

public import CertifiedAttention.Level

/-!
# Dyadic resolution and the optimal exponents

We may restrict an upper-bound search to levels d t. The bound on the
diameter is then H / 2^t. All constants in this module are explicit.
-/
@[expose] public section
noncomputable section

namespace CertifiedAttention.Resolution
open Real Taylor Level

def scale (t : ℕ) : ℝ := ((2:ℝ)^t)⁻¹

theorem scale_pos (t : ℕ) : 0 < scale t := by unfold scale; positivity

theorem scale_le (t : ℕ) : scale t ≤ 1 := by
  rw [scale, inv_le_one₀ (by positivity : (0:ℝ) < 2^t)]
  exact one_le_pow₀ (by norm_num)

theorem rem_scale (r t : ℕ) {θ : ℝ} (h : 0 ≤ θ) :
    rem r (θ * scale t) ≤ rem r θ * scale t ^ (r+1) := by
  have hs := scale_pos t
  have hex := Real.exp_le_exp.mpr (mul_le_of_le_one_right h (scale_le t))
  rw [rem, rem, mul_pow, ← mul_div_right_comm]
  exact div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hex (by positivity : 0 ≤ θ^(r+1) * scale t^(r+1))).trans_eq
      (by ring)) (by positivity)

theorem bounded_rate (r t : ℕ) {M θ : ℝ} (hm : 0 ≤ M) (h : 0 ≤ θ) :
    budget r M (2*M) (θ * scale t) ≤ budget r M (2*M) θ * scale t ^ (r+1) := by
  rw [budget, budget, add_mul, mul_assoc (4*M), mul_assoc (2*M)]
  apply add_le_add
  · refine mul_le_mul_of_nonneg_left ((rem_scale _ _ h).trans ?_) (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (scale_pos t).le (scale_le t)
      (Nat.le_succ _)) (rem_nonneg _ h)
  · exact mul_le_mul_of_nonneg_left (rem_scale _ _ h) (by positivity)

theorem lipschitz_rate (r t : ℕ) {M θ B : ℝ} (hm : 0 ≤ M) (h : 0 ≤ θ) (hb : 0 ≤ B) :
    budget r M (min (2*M) (B * scale t)) (θ * scale t) ≤
    budget r M B θ * scale t ^ (r+2) := by
  have hs := scale_pos t
  rw [budget, budget, add_mul, mul_assoc (4*M)]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (rem_scale _ _ h) (by positivity)
  · have hθ : 0 ≤ θ * scale t := by positivity
    refine (mul_le_mul (min_le_right _ _) (rem_scale r t h) (rem_nonneg _ hθ)
      (by positivity)).trans_eq ?_
    rw [pow_succ _ (r+1)]
    ring

def target (d p n : ℕ) (ε : ℝ) := min (n : ℝ) ((ε⁻¹)^((d:ℝ)/p))

theorem root_pow (d p : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((p:ℝ)⁻¹)) ^ d = x ^ ((d:ℝ)/p) := by
  rw [← rpow_mul_natCast hx, div_eq_mul_inv, mul_comm]

def upperConst (d p b : ℕ) (C : ℝ) :=
  max 1 (b:ℝ) * 2^d * ((max 1 C) ^ ((d:ℝ)/p))

theorem sufficient_level (d p : ℕ) (hp : p ≠ 0) {C ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ t : ℕ, C * scale t^p ≤ ε ∧
      (2:ℝ)^(d*t) ≤ 2^d * (max 1 C)^((d:ℝ)/p) * (ε⁻¹)^((d:ℝ)/p) := by
  let z := max 1 C
  have hz : 1 ≤ z := le_max_left _ _
  have hz' : 0 < z := by linarith
  let x := (z*ε⁻¹)^((p:ℝ)⁻¹)
  have hx : 1 ≤ x := Real.one_le_rpow
    (one_le_mul_of_one_le_of_one_le hz ((one_le_inv₀ he).mpr he')) (by positivity)
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near hx (by norm_num : (1:ℝ) < 2)
  refine ⟨j+1, ?_, ?_⟩
  · have hpow := pow_le_pow_left₀ (by linarith : 0 ≤ x) hj'.le p
    unfold x at hpow
    rw [Real.rpow_inv_natCast_pow (by positivity) hp] at hpow
    rw [scale, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have hzc : C ≤ z := le_max_right _ _
    rw [← div_eq_mul_inv, div_le_iff₀ he] at hpow
    linarith
  · rw [Nat.mul_comm, pow_mul]
    calc
      _ ≤ (2*x)^d := pow_le_pow_left₀ (by positivity) (by rw [pow_succ, mul_comm]; gcongr) _
      _ = _ := by
        rw [mul_pow]
        unfold x
        rw [root_pow _ _ (by positivity), Real.mul_rpow hz'.le (by positivity), ← mul_assoc]

/-- Level selection with an explicit full-scan branch for a shallow or expensive level. -/
theorem choose (d p n b J : ℕ) (hp : p ≠ 0) {C ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (hn : n ≤ b*2^J) :
    let W := upperConst d p b C * target d p n ε
    (n:ℝ) ≤ W ∨ ∃ t, d*t ≤ J ∧ C * scale t^p ≤ ε ∧ (2:ℝ)^(d*t) ≤ W := by
  obtain ⟨t,ht,hc⟩ := sufficient_level d p hp (C := C) he he'
  let A := max 1 (b:ℝ)
  have ha : 1 ≤ A := le_max_left _ _
  have hb : (b:ℝ) ≤ A := le_max_right _ _
  have hu : 1 ≤ upperConst d p b C :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha
      (one_le_pow₀ (by norm_num))) (Real.one_le_rpow (le_max_left _ _) (by positivity))
  dsimp only
  unfold target
  rw [mul_min_of_nonneg _ _ (by linarith : 0 ≤ upperConst d p b C)]
  have hsc : (n:ℝ) ≤ upperConst d p b C * n := le_mul_of_one_le_left (by positivity) hu
  have hcost : A * 2^(d*t) ≤ upperConst d p b C * (ε⁻¹)^((d:ℝ)/p) := by
    refine (mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ A)).trans_eq ?_
    unfold upperConst A
    ring
  by_cases h : (n:ℝ) ≤ A * 2^(d*t) ∧ (n:ℝ) ≤ 2^(d*t)
  · exact Or.inl (le_min hsc (h.1.trans hcost))
  have htn : (2:ℝ)^(d*t) ≤ A * 2^(d*t) := le_mul_of_one_le_left (by positivity) ha
  have hlt : (2:ℝ)^(d*t) < n := lt_of_not_ge fun hh ↦ h ⟨hh.trans htn, hh⟩
  by_cases htJ : d*t ≤ J
  · exact Or.inr ⟨t, htJ, ht, le_min (hlt.le.trans hsc) (htn.trans hcost)⟩
  · left
    apply le_min hsc
    apply le_trans _ hcost
    have hnc : (n:ℝ) ≤ (b:ℝ)*2^J := by exact_mod_cast hn
    exact hnc.trans (mul_le_mul hb (pow_le_pow_right₀ (by norm_num) (le_of_not_ge htJ))
      (by positivity) (by linarith))

end CertifiedAttention.Resolution
