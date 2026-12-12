module

public import CertifiedAttention.Geometry
public import CertifiedAttention.Sharp
public import CertifiedAttention.TiltCalculus

/-!
# Theorems 2, 5 and 6 · Eqs. (6), (11)

The raw-cache adversary works in one output column. The rotation and gauge results concern
exact scores. The imports supply the ellipsoid argument, two-point bracket and query-tilt
calculus for Theorems 3, 4 and 7.
-/

@[expose] public section
noncomputable section
namespace CertifiedAttention
open Finset Real

/-! Theorem 2. A deterministic answer must work for every completion agreeing
with the transcript. Work in one value column; one changed key coordinate
can give a single score `u` while all other scores stay zero. -/
namespace Raw
variable {ι D : Type*} [Fintype ι] [DecidableEq ι]

def out (s v : ι → ℝ) := (∑ i, exp (s i) * v i) / mass s univ

def raise (i : ι) (u : ℝ) (j : ι) : ℝ := if j = i then u else 0

def fill (v : ι → ℝ) (U : Finset ι) (b : ℝ) (j : ι) : ℝ := if j ∈ U then b else v j

omit [DecidableEq ι] in
/-- Theorem 2, Eq. (6). Zero scores give the uniform value average on the reference transcript. -/
theorem uniform (v : ι → ℝ) : out 0 v = (∑ j, v j) / Fintype.card ι := by simp [out, mass]

/-- Theorem 2, Eq. (6). Compute the output after raising one score on a balanced column. -/
theorem changed (v : ι → ℝ) (hz : ∑ j, v j = 0) (i : ι) (u : ℝ) :
    out (raise i u) v = v i * ((exp u - 1) / (Fintype.card ι - 1 + exp u)) := by
  have h (j : ι) : exp (raise i u j) = 1 + if j = i then exp u - 1 else 0 := by
    by_cases hj : j = i <;> simp [raise, hj]
  have hd : mass (raise i u) univ = Fintype.card ι - 1 + exp u := by
    simp only [mass, h, sum_add_distrib]; simp; ring
  rw [out, hd]
  simp only [h, add_mul, one_mul, ite_mul, zero_mul, sum_add_distrib, hz]
  simp; ring

/-- Theorem 2, Eq. (6). One answer cannot cover both indistinguishable key completions. -/
theorem key_adversary (v : ι → ℝ) (hz : ∑ j, v j = 0) (i : ι) (hi : |v i| = 1)
    {u ε : ℝ} (hgap : 2 * ε < (exp u - 1) / (Fintype.card ι - 1 + exp u)) (a : ℝ) :
    ε < |out 0 v - a| ∨ ε < |out (raise i u) v - a| := by
  have h := abs_sub_le (out (raise i u) v) a (out 0 v)
  rw [abs_sub_comm a, uniform, hz, zero_div, sub_zero, changed v hz, abs_mul, hi, one_mul] at h
  rw [uniform, hz, zero_div, changed v hz]
  by_contra! hn
  exact (not_lt_of_ge ((le_abs_self _).trans h)) (by linarith)

/-- Theorem 2, Eq. (6). Opposite completions of the unread entries differ by twice their uniform
share. -/
theorem value_gap (v : ι → ℝ) (U : Finset ι) :
    out 0 (fill v U 1) - out 0 (fill v U (-1)) = 2 * U.card / Fintype.card ι := by
  rw [uniform, uniform, ← sub_div, ← sum_sub_distrib]
  have h (j : ι) : fill v U 1 j - fill v U (-1) j = if j ∈ U then (2 : ℝ) else 0 := by
    by_cases hj : j ∈ U <;> simp [fill, hj]; norm_num
  simp only [h, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_comm]

/-- Theorem 2, Eq. (6). A common valid answer bounds the number of unread entries in a column. -/
theorem value_adversary [Nonempty ι] (v : ι → ℝ) (U : Finset ι) {a ε : ℝ}
    (hp : |out 0 (fill v U 1) - a| ≤ ε) (hm : |out 0 (fill v U (-1)) - a| ≤ ε) :
    U.card ≤ ⌊ε * Fintype.card ι⌋₊ := by
  have h := abs_sub_le (out 0 (fill v U 1)) a (out 0 (fill v U (-1)))
  rw [abs_sub_comm a, value_gap] at h
  have e := (le_abs_self _).trans (h.trans (add_le_add hp hm))
  have hn : (0 : ℝ) < Fintype.card ι := by positivity
  apply Nat.le_floor
  linarith [(div_le_iff₀ hn).mp e]

/-- Theorem 2, Eq. (6). Unread key and value perturbations on the **same** balanced transcript. The
premise on `a` is validity on all admissible completions, not a statement about the unobserved
entries. -/
theorem minimax [Nonempty ι] [Fintype D] [DecidableEq D]
    (q x : D → ℝ) (v : ι → ℝ) (readK : ι → D → Prop) (U : Finset ι)
    {u ε a : ℝ} (hu : ∀ c, q c * x c = u)
    (hz : ∑ i, v i = 0) (hv : ∀ i, |v i| = 1)
    (hgap : 2 * ε < (exp u - 1) / (Fintype.card ι - 1 + exp u))
    (valid : ∀ (k : ι → D → ℝ) (w : ι → ℝ),
      (∀ j, k j = 0 ∨ ∃ c, k j = fun d ↦ if d = c then x c else 0) →
      (∀ j d, readK j d → k j d = 0) → (∀ j, |w j| ≤ 1) →
      (∀ j, j ∉ U → w j = v j) → |out (fun j ↦ q ⬝ᵥ k j) w - a| ≤ ε) :
    (∀ i c, readK i c) ∧ U.card ≤ ⌊ε * Fintype.card ι⌋₊ := by
  have base (w : ι → ℝ) (hw : ∀ j, |w j| ≤ 1) (he : ∀ j, j ∉ U → w j = v j) :
      |out 0 w - a| ≤ ε := by
    change |out (fun _ ↦ 0) w - a| ≤ ε
    simpa using valid 0 w (fun _ ↦ Or.inl rfl) (fun _ _ _ ↦ rfl) hw he
  constructor
  · intro i c
    by_contra hn
    let k (j : ι) (d : D) := if j = i then (if d = c then x c else 0) else 0
    have hk (j : ι) : k j = 0 ∨ ∃ e, k j = fun d ↦ if d = e then x e else 0 := by
      by_cases hj : j = i
      · exact Or.inr ⟨c, by funext; simp [k, hj]⟩
      · left; funext; simp [k, hj]
    have hr (j : ι) (d : D) (h : readK j d) : k j d = 0 := by
      by_cases hj : j = i <;> by_cases hd : d = c <;> simp [k, hj, hd]
      subst j; subst d; contradiction
    have hs : (fun j ↦ q ⬝ᵥ k j) = raise i u := by
      funext j
      by_cases hj : j = i <;> simp [dotProduct, k, hj, raise, mul_ite, hu]
    have hp := valid k v hk hr (fun j ↦ (hv j).le) (fun _ _ ↦ rfl)
    rw [hs] at hp
    exact (key_adversary v hz i (hv i) hgap a).elim
      (not_lt_of_ge (base v (fun j ↦ (hv j).le) (fun _ _ ↦ rfl))) (not_lt_of_ge hp)
  · apply value_adversary v U (a := a)
    all_goals
      apply base
      · intro j; by_cases hj : j ∈ U <;> simp [fill, hj, hv]
      · intro j hj; simp [fill, hj]
end Raw

/-! Theorem 5: orthogonal rotation and the harmonic dephasing bound. -/
/-- Theorem 5(i). The real two-coordinate rotation preserves squared length. -/
theorem rotation_energy (x y θ : ℝ) :
    (cos θ * x - sin θ * y) ^ 2 + (sin θ * x + cos θ * y) ^ 2 = x ^ 2 + y ^ 2 := by
  linear_combination (x ^ 2 + y ^ 2) * Real.cos_sq_add_sin_sq θ

/-- Theorem 5(ii–iii). Bound the unnormalized phasor sum away from a resonance. -/
theorem dirichlet (n : ℕ) (ω : ℝ) (h : sin (ω / 2) ≠ 0) :
    ‖∑ j ∈ range n, Complex.exp (j * (Complex.I * (ω : ℂ)))‖ ≤ 1 / |sin (ω / 2)| := by
  let z := Complex.exp (Complex.I * (ω : ℂ))
  have hz : ‖z‖ = 1 := Complex.norm_exp_I_mul_ofReal ω
  have hd : ‖z - 1‖ = 2 * |sin (ω / 2)| := by
    rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hb := norm_sub_le (z ^ n) 1
  rw [← geom_sum_mul z n, norm_mul, hd, norm_pow, hz, one_pow, norm_one] at hb
  simp only [Complex.exp_natCast_mul]
  apply (le_div_iff₀ (abs_pos.mpr h)).mpr
  change ‖∑ j ∈ range n, z ^ j‖ * |sin (ω / 2)| ≤ 1
  linarith

/-- Theorem 5(ii). Multiplication by a complex phasor on a real coordinate plane. -/
def phasor (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ := !![z.re, -z.im; z.im, z.re]

/-- Theorem 5(iii). The commuting and anticommuting blocks stay orthogonal after
left multiplication by their separate difference- and sum-frequency phasors. -/
theorem rotary_pythagoras (u v : ℂ) (a b c d : ℝ) :
    frobSq (phasor u * !![a, -b; b, a] + phasor v * !![c, d; d, -c]) =
      ‖u‖ ^ 2 * frobSq !![a, -b; b, a] + ‖v‖ ^ 2 * frobSq !![c, d; d, -c] := by
  simp [frobSq_sum, phasor, Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply]
  ring

/-! Theorem 6: a gauge and its inverse, and the nuclear-to-Frobenius tail ratio. -/
open Matrix
open scoped Matrix

/-- Theorem 6, Eq. (11). A gauge on queries and the inverse gauge on keys leave each score
unchanged. -/
theorem gauge_score {D : Type*} [Fintype D] [DecidableEq D] (G H : Matrix D D ℝ)
    (hi : G * H = 1) (q k : D → ℝ) : (Gᵀ *ᵥ q) ⬝ᵥ (H *ᵥ k) = q ⬝ᵥ k := by
  rw [mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, hi, one_mulVec]

/-- Theorem 6, Eq. (11). The nuclear-to-Frobenius ratio on a tail of size `D − r` is at most its
square root. -/
theorem nuclear_ratio {ι : Type*} (T : Finset ι) (s : ι → ℝ) :
    √((∑ i ∈ T, s i) ^ 2 / ∑ i ∈ T, s i ^ 2) ≤ √(T.card : ℝ) := by
  apply sqrt_le_sqrt
  by_cases hz : ∑ i ∈ T, s i ^ 2 = 0
  · simp [hz]
  exact (div_le_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm hz))).mpr (share_sq_le T s)

end CertifiedAttention
