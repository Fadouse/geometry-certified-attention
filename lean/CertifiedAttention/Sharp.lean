module

public import CertifiedAttention.Moments

/-!
# Theorem 4(i–iv) · Eqs. (8)–(10)

Apply the bracket to equiprobable rows and control the cubic expansion by an explicit
fourth-order remainder. Here `v` is the variance and `D` bounds the absolute centered scores.
-/

@[expose] public section
noncomputable section
namespace CertifiedAttention.Bennett
open Finset Real Node
variable {ι : Type*} [Fintype ι] {v l u D : ℝ}

section Uniform
variable [Nonempty ι]

/-- Theorem 4(ii), Eqs. (4), (8). Identify the uniform law's CGF with the score block's `kappa`. -/
theorem uniform_cgf (x : ι → ℝ) (h₁ : ∑ i, x i = 0)
    (h₂ : ∑ i, x i ^ 2 = Fintype.card ι * v) : (uniform x h₁ h₂).cgf = kappa x := by
  simp only [Law.cgf, Law.E, uniform, ← mul_sum, kappa, avg, boltz, div_eq_inv_mul]

/-- Theorem 4, zero-variance case. All scores and the CGF vanish, including on a centered singleton. -/
theorem constant_block (x : ι → ℝ) (h : avg (fun i ↦ x i ^ 2) = 0) :
    (∀ i, x i = 0) ∧ kappa x = 0 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  have hs := (div_eq_zero_iff.mp h).resolve_right hn
  have hx (i : ι) : x i = 0 := sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (x j))).mp hs i (mem_univ _))
  refine ⟨hx, ?_⟩
  unfold kappa boltz; simp [hx, avg_const]

/-- Theorem 4(i–iii), Eqs. (8)–(9). Compute both clipped endpoints from the original envelope and
variance. -/
theorem capped_block (x : ι → ℝ) (hm : 2 ≤ Fintype.card ι) (hv : 0 < v)
    (h₁ : avg x = 0) (h₂ : avg (fun i ↦ x i ^ 2) = v)
    (hl : l < 0) (hu : 0 < u) (h : ∀ i, x i ∈ Set.Icc l u) :
    let t := √((Fintype.card ι - 1 : ℝ) * v)
    let a := max l (-t)
    let b := min u t
    (∀ i, x i ∈ Set.Icc a b) ∧ v ≤ -a * b ∧ B v a ≤ kappa x ∧ kappa x ≤ B v b ∧
      B v b - B v a ≤ v * (phi b - phi a) := by
  let t := √((Fintype.card ι - 1 : ℝ) * v)
  have hm' : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hm
  have ht : 0 < t := sqrt_pos.mpr (mul_pos (by linarith) hv)
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  have hz : ∑ i, x i = 0 := (div_eq_zero_iff.mp h₁).resolve_right hn
  have hq : ∑ i, x i ^ 2 = Fintype.card ι * v := ((div_eq_iff hn).mp h₂).trans (mul_comm _ _)
  have hc (i : ι) : x i ∈ Set.Icc (max l (-t)) (min u t) := by
    have hh : |x i| ≤ t := samuelson univ x hz (by simpa using hq) (mem_univ i)
    exact ⟨max_le (h i).1 (abs_le.mp hh).1, le_min (h i).2 (abs_le.mp hh).2⟩
  have ha := max_lt hl (neg_neg_of_pos ht)
  have hb := lt_min hu ht
  have hs := (uniform x hz hq).variance_cap hc
  obtain ⟨hmn, hmx⟩ := bracket (uniform x hz hq) hv ha hb hc
  rw [uniform_cgf] at hmn hmx
  exact ⟨hc, hs, hmn, hmx, (width hv ha hb hs).2⟩
end Uniform

variable (P : Law ι v)

/-- Theorem 4(iv), Eq. (10). A uniform error on the support bounds the error in expectation. -/
theorem Law.compare {f g : ℝ → ℝ} {r : ℝ} (h : ∀ i, |f (P.x i) - g (P.x i)| ≤ r) :
    |P.E f - P.E g| ≤ r := by
  unfold Law.E
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, P.w i * r := sum_le_sum fun i _ ↦ by
      rw [← mul_sub, abs_mul, abs_of_nonneg (P.pos i)]
      exact mul_le_mul_of_nonneg_left (h i) (P.pos i)
    _ = _ := by rw [← sum_mul, P.total, one_mul]

/-- Theorem 4(iv), Eq. (10). Control the linearization error of the logarithm above one. -/
theorem log_error {y : ℝ} (hy : 1 ≤ y) : |log y - (y - 1)| ≤ (y - 1) ^ 2 := by
  have hp := zero_lt_one.trans_le hy
  have h := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at h
  rw [abs_of_nonpos (sub_nonpos.mpr (log_le_sub_one_of_pos hp))]
  calc
    _ ≤ (y - 1) ^ 2 / y := by
      have he : (y - 1) ^ 2 / y = y - 2 + y⁻¹ := by field_simp; ring
      rw [he]; linarith
    _ ≤ _ := div_le_self (sq_nonneg _) hy

def cubicPoly (x : ℝ) := 1 + x + x ^ 2 / 2 + x ^ 3 / 6

/-- Theorem 4(iv), Eq. (10). Bound the exponential's cubic Taylor remainder on the unit interval
about zero. -/
theorem exp_cubic {x : ℝ} (hx : |x| ≤ D) (hd : D ≤ 1) :
    |exp x - cubicPoly x| ≤ D ^ 4 := by
  have h := exp_bound (hx.trans hd) (n := 4) (by norm_num)
  norm_num [sum_range_succ, Nat.factorial] at h
  unfold cubicPoly
  convert h.trans (show _ ≤ D ^ 4 by
    linarith [pow_le_pow_left₀ (abs_nonneg x) hx 4, pow_nonneg ((abs_nonneg x).trans hx) 4]) using 2

/-- Theorem 4(iv), Eq. (10). Expand the finite-law CGF with a uniform fourth-order remainder. -/
theorem Law.cubic (h : ∀ i, |P.x i| ≤ D) (hd : D ≤ 1) :
    |P.cgf - (v / 2 + P.E (fun x ↦ x ^ 3) / 6)| ≤ 2 * D ^ 4 := by
  have h2 := P.compare (f := exp) (g := fun x ↦ 1 + 1 * x + 0 * x ^ 2)
    (r := D ^ 2) (fun i ↦ by
      obtain ⟨hp, hq⟩ := Small.remainder (h i) hd
      rw [show 1 + 1 * P.x i + 0 * P.x i ^ 2 = 1 + P.x i by ring, ← sub_sub,
        abs_of_nonneg hp]
      linarith [sq_nonneg D])
  rw [P.E_quadratic, zero_mul, add_zero] at h2
  have hlog := log_error P.one_le_exp
  have hm := (P.compare (f := exp) (g := cubicPoly) (fun i ↦ exp_cubic (h i) hd))
  have he : P.E cubicPoly = 1 + v / 2 + P.E (fun x ↦ x ^ 3) / 6 := by
    simp only [Law.E, cubicPoly, mul_add, mul_one, ← mul_div_assoc, sum_add_distrib,
      ← sum_div, P.total, P.center, P.moment, add_zero]
  rw [he] at hm
  have hl : (P.E exp - 1) ^ 2 ≤ D ^ 4 := by
    simpa only [sq_abs, ← pow_mul] using pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [Law.cgf, abs_le]
  constructor <;> linarith [(abs_le.mp hm).1, (abs_le.mp hm).2,
    (abs_le.mp hlog).1, (abs_le.mp hlog).2]

/-- Theorem 4(iv), Eq. (10). Compute the third moment of the extremal pair. -/
theorem atoms_third (hv : 0 < v) {a : ℝ} (ha : a ≠ 0) :
    (atoms hv ha).E (fun x ↦ x ^ 3) = v * (a - v / a) := by
  simp [Law.E, atoms]; field_simp; ring

/-- Theorem 4(iv), Eq. (10). The two extremal CGFs differ by the paper's cubic coefficient with an
explicit uniform remainder, even as one contact approaches an endpoint. -/
theorem cubic_width (hv : 0 < v) (hl : l < 0) (hu : 0 < u) (hc : v ≤ -l * u)
    (hd : u - l ≤ 1) :
    |B v u - B v l - v * (u - l) / 6 * (1 - v / |l * u|)| ≤ 4 * (u - l) ^ 4 := by
  have hb {x : ℝ} (hx : x ∈ Set.Icc l u) : |x| ≤ u - l :=
    abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨hm, hp⟩ := atoms_supported hv hl hu hc
  have h₁ := (atoms hv hl.ne).cubic (fun i ↦ hb (hm i)) hd
  have h₂ := (atoms hv hu.ne').cubic (fun i ↦ hb (hp i)) hd
  rw [atoms_cgf, atoms_third] at h₁ h₂
  have he : v * (u - l) / 6 * (1 - v / |l * u|) =
      (v * (u - v / u) - v * (l - v / l)) / 6 := by
    rw [abs_of_neg (mul_neg_of_neg_of_pos hl hu)]
    field_simp [hl.ne, hu.ne']; ring
  rw [he, abs_le]
  constructor <;> linarith [(abs_le.mp h₁).1, (abs_le.mp h₁).2, (abs_le.mp h₂).1, (abs_le.mp h₂).2]

end CertifiedAttention.Bennett
