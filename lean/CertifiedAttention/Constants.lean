module

public import CertifiedAttention.Bennett

/-!
# Theorem 12(a.i) · Eqs. (9), (23)

Explicit Taylor inequalities on `0 ≤ θ ≤ 1` give the closure constants. The last lemma is a
global cosh estimate for the symmetric leaves in Theorem 12(b.iv).
-/

@[expose] public section
noncomputable section
namespace CertifiedAttention.Small
open Finset Real Bennett
variable {θ w : ℝ}

/-- Theorem 12(a.i), Eqs. (9), (23). Two Taylor bounds give the explicit cubic coefficient on the
unit interval. -/
theorem cubic (h : 0 ≤ θ) (h1 : θ ≤ 1) : 2 * (sinh θ - θ) ≤ 0.3505 * θ ^ 3 := by
  have hp := (abs_le.mp (exp_bound (x := θ) (by rwa [abs_of_nonneg h]) (n := 8) (by norm_num))).2
  have hm := (abs_le.mp (exp_bound (x := -θ) (by rwa [abs_neg, abs_of_nonneg h])
    (n := 8) (by norm_num))).1
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_nonneg h] at hp hm
  rw [sinh_eq]
  linarith [pow_le_pow_of_le_one h h1 (show 3 ≤ 5 by norm_num),
    pow_le_pow_of_le_one h h1 (show 3 ≤ 7 by norm_num),
    pow_le_pow_of_le_one h h1 (show 3 ≤ 8 by norm_num), pow_nonneg h 3]

/-- Theorem 12(a.i), Eq. (23). Control the order-zero hyperbolic factor by a linear function. -/
theorem sinh_bound (h : 0 ≤ θ) (h1 : θ ≤ 1) : sinh θ ≤ 1.1753 * θ := by
  linarith [cubic h h1, pow_le_pow_of_le_one h h1 (show 1 ≤ 3 by norm_num)]

/-- Theorem 12(a.i), Eq. (23). Convexity converts the log width to a relative mass bound. -/
theorem exp_width (h : 0 ≤ θ) (h1 : θ ≤ 1) (hw : w ≤ 2 * (sinh θ - θ)) :
    exp w ≤ 1 + 0.42 * θ ^ 3 := by
  have hc : exp 0.3505 ≤ 1.42 := by
    have he := Real.exp_bound' (x := 0.3505) (by norm_num) (by norm_num) (n := 4) (by norm_num)
    norm_num [sum_range_succ, Nat.factorial] at he
    linarith
  have h3 := pow_nonneg h 3
  have h3' := pow_le_one₀ h h1 (n := 3)
  have hh := convexOn_exp.2 (Set.mem_univ (0.3505 : ℝ)) (Set.mem_univ (0 : ℝ))
    h3 (sub_nonneg.mpr h3') (by ring : θ ^ 3 + (1 - θ ^ 3) = 1)
  simp only [smul_eq_mul, mul_zero, add_zero, exp_zero] at hh
  refine (exp_le_exp.mpr ((hw.trans (cubic h h1)).trans_eq (mul_comm _ _))).trans (hh.trans ?_)
  linarith [mul_le_mul_of_nonneg_left hc h3]

/-- Theorem 12(a.i), Eq. (23). Control the first-order exponential remainder by a quadratic. -/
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

/-- Theorem 12(a.i), Eq. (23). The inverse exponential contracts nonnegative CGF gaps. -/
theorem inverse_gap {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    exp (-a) - exp (-b) ≤ b - a := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (a - b)) (exp_pos (-a)).le
  rw [← exp_add, show -a + (a - b) = -b by ring] at h
  have hh := exp_le_one_iff.mpr (neg_nonpos.mpr ha)
  nlinarith [mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hab)]

/-- Theorem 12(a.i), Eq. (23). Bound the coefficient in the spread-sensitive alternative. -/
theorem spread_coeff : √(exp 2 - 3) ≤ 2.096 := by
  rw [sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
  nlinarith [Real.exp_one_lt_d9, exp_pos 1]

/-- Theorem 12(b.iv), Eq. (30). A global quadratic minorant of cosh controls a symmetric leaf. -/
theorem cosh_lower (x : ℝ) : 1 + x ^ 2 / 2 ≤ cosh x := by
  have h : (x / 2) ^ 2 ≤ sinh (x / 2) ^ 2 := by
    rcases le_total 0 (x / 2) with hx | hx
    · exact pow_le_pow_left₀ hx (self_le_sinh_iff.mpr hx) 2
    · nlinarith [sinh_le_self_iff.mpr hx]
  have e := cosh_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring] at e
  linarith [cosh_sq_sub_sinh_sq (x / 2)]

end CertifiedAttention.Small
