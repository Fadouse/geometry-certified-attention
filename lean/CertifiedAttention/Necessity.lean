module

public import CertifiedAttention.Rates

/-!
# Theorem 12(b.iii) · Eq. (29)

The mixing step uses leaf occupancies `m`, conditional mass shares `p` and chi factors `c`.
The necessary mass bound applies to any traversal; `cold` indexes exactly the non-exact
frontier nodes.
-/

@[expose] public section
noncomputable section
namespace CertifiedAttention.Frontier
open Finset Real
variable {ι : Type*} [Fintype ι]

/-- Theorem 12(b.iii), Eq. (29). The mixing identity `hmix` is the disjoint-leaf decomposition of `m
∑ p²`; `m i` need not be the same for every leaf. -/
theorem chi_mixing (m p c : ι → ℝ) (hm : ∀ i, 0 < m i) (hp : ∀ i, 0 ≤ p i)
    (ht : ∑ i, p i = 1) {χ χ₀ : ℝ} (hc : 0 ≤ χ) (h₀ : 0 ≤ χ₀) (hf : ∀ i, χ₀ ≤ c i)
    (hmix : 1 + χ ^ 2 = (∑ i, p i ^ 2 * (1 + c i ^ 2) / m i) * ∑ i, m i) :
    χ₀ ≤ χ := by
  have hh := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (r := fun i ↦ p i * √(1 + c i ^ 2))
    (f := fun i ↦ p i ^ 2 * (1 + c i ^ 2) / m i) (g := m)
    (fun i _ ↦ by have := hm i; positivity) (fun i _ ↦ (hm i).le)
    (fun i _ ↦ by rw [mul_pow, sq_sqrt (by positivity), div_mul_cancel₀ _ (hm i).ne'])
  have hle : √(1 + χ₀ ^ 2) ≤ ∑ i, p i * √(1 + c i ^ 2) := by
    calc
      _ = ∑ i, p i * √(1 + χ₀ ^ 2) := by rw [← sum_mul, ht, one_mul]
      _ ≤ _ := sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀ h₀ (hf i) 2) _)) (hp i)
  have hsq := (pow_le_pow_left₀ (sqrt_nonneg _) hle 2).trans hh
  rw [sq_sqrt (by positivity), ← hmix] at hsq
  nlinarith

/-- Theorem 12(b.iii), Eqs. (19), (29). The mixing expression itself is obtained simply by
collecting the squared conditional row probabilities in each nonempty leaf. -/
theorem mix_identity {J : ι → Type*} [∀ i, Fintype (J i)] (m p c : ι → ℝ)
    (r : ∀ i, J i → ℝ) (hm : ∀ i, 0 < m i)
    (h : ∀ i, 1 + c i ^ 2 = m i * ∑ j, r i j ^ 2) :
    (∑ i, m i) * (∑ i, ∑ j, (p i * r i j) ^ 2) =
    (∑ i, p i ^ 2 * (1 + c i ^ 2) / m i) * ∑ i, m i := by
  rw [mul_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  simp only [mul_pow, ← mul_sum, h i]
  have := hm i
  field_simp

variable {E : Type*} [NormedAddCommGroup E]

/-- Theorem 12(b.iii), Eq. (29). Both pruning and order-zero closure pay the minimum of the two
local floors. -/
theorem node_floor (k : Mode) (v A : E) {l z u a Z s χ e M : ℝ}
    (hs : 0 ≤ s * χ) (hm : 0 ≤ M) (hk : k ≠ .exactNode) (hl : 0 < l) (hlu : l ≤ u) (ha : 0 ≤ a)
    (hp : 0 ≤ z / Z) (hπ : z / Z ≤ share u a) (he : s * χ ≤ e) :
    z / Z * min (s * χ) M ≤ eta k l u a e M v A := by
  have h₀ := hp.trans hπ
  cases k with
  | exactNode => exact False.elim (hk rfl)
  | closed =>
    rw [eta]
    refine le_add_of_nonneg_of_le (mul_nonneg (delta_bounds hl hlu ha).1 (norm_nonneg _)) ?_
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hp).trans (mul_le_mul hπ he hs h₀)
  | pruned =>
    rw [eta]
    apply mul_le_mul hπ
    · exact min_le_min (he.trans (le_add_of_nonneg_left (norm_nonneg _)))
        (le_add_of_nonneg_left (norm_nonneg _))
    · exact le_min hs hm
    · exact h₀

variable [DecidableEq ι]

/-- Theorem 12(b.iii), Eq. (29). Sum the local prices over the non-exact nodes using true mass
shares. -/
theorem necessity (k : ι → Mode) (l z u e : ι → ℝ) (v : ι → E) (A : E)
    (cold : Finset ι) {s χ M ε : ℝ} (hs : 0 < s) (hc : 0 < χ) (hm : 0 < M)
    (hl : ∀ i, 0 < l i) (hlz : ∀ i, l i ≤ z i) (hzu : ∀ i, z i ≤ u i)
    (hk : ∀ i, i ∈ cold ↔ k i ≠ .exactNode)
    (he : ∀ i ∈ cold, s * χ ≤ e i) (ht : totalCost k l u e M v A ≤ ε) :
    ∑ i ∈ cold, z i / (∑ j, z j) ≤ ε / min (s * χ) M := by
  rw [le_div_iff₀ (lt_min (mul_pos hs hc) hm), sum_mul]
  refine le_trans ?_ ht
  unfold totalCost
  rw [← sum_subset (f := fun i ↦ eta (k i) (l i) (u i) (others l i) (e i) M (v i) A) (subset_univ cold) (by
    intro i _ hi
    have h : k i = .exactNode := by by_contra hn; exact hi ((hk i).mpr hn)
    rw [h, eta])]
  apply sum_le_sum
  intro i hi
  have hz (j : ι) : 0 < z j := (hl j).trans_le (hlz j)
  exact node_floor (k i) _ _ (mul_pos hs hc).le hm.le ((hk i).mp hi) (hl i) ((hlz i).trans (hzu i))
    (others_nonneg (fun j ↦ (hl j).le) i)
    (div_nonneg (hz i).le (sum_nonneg fun j _ ↦ (hz j).le))
    (mass_brackets l z u hl hlz hzu i).2 (he i hi)

omit [DecidableEq ι] in
/-- Theorem 12(b.iii), Eq. (29). A uniform upper bound on row probability converts required mass to
a row count. -/
theorem rows_required [Nonempty ι] (s : ι → ℝ) (read : Finset ι) {lo hi δ : ℝ}
    (hb : ∀ i, lo ≤ s i ∧ s i ≤ hi) (ht : 1 - δ ≤ ∑ i ∈ read, prob s univ i) :
    (1 - δ) * Fintype.card ι * exp (-(hi - lo)) ≤ read.card := by
  have hm : (Fintype.card ι : ℝ) * exp lo ≤ mass s univ := by
    simpa [mass] using sum_le_sum (s := univ) (fun i _ ↦ exp_le_exp.mpr (hb i).1)
  have hc : (0 : ℝ) < Fintype.card ι := by positivity
  have hp (i : ι) : prob s univ i ≤ exp hi / (Fintype.card ι * exp lo) :=
    div_le_div₀ (exp_pos _).le (exp_le_exp.mpr (hb i).2) (by positivity) hm
  have h := ht.trans (sum_le_sum (s := read) (fun i _ ↦ hp i))
  rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, le_div_iff₀ (by positivity)] at h
  rw [neg_sub, exp_sub, ← mul_div_assoc, div_le_iff₀ (exp_pos _)]
  linarith

end CertifiedAttention.Frontier
