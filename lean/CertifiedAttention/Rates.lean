module

public import CertifiedAttention.Frontier
public import CertifiedAttention.NodeBounds

/-!
# Theorem 12(a) · Eqs. (23)–(25)

Aggregate local bounds over a mixed closed/exact frontier without a distributional assumption
on node masses. Here `D` is the value diameter, `s` a bound on value spread, and `θ` a score
radius. The final lemmas distinguish maximum leaf size from equal occupancy.
-/

@[expose] public section
noncomputable section
namespace CertifiedAttention.Frontier
open Finset Real
variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Theorem 12(a.i), Eq. (23). A closed ball is stable under nonnegative, normalized combinations. -/
theorem bary_radius (w : ι → ℝ) (v : ι → E) (x : E) {D : ℝ}
    (hw : ∀ i, 0 ≤ w i) (ht : 0 < ∑ i, w i) (hv : ∀ i, ‖x - v i‖ ≤ D) :
    ‖x - bary w v‖ ≤ D := by
  have he : (∑ i, w i) • (x - bary w v) = ∑ i, w i • (x - v i) := by
    rw [smul_sub, bary, smul_inv_smul₀ ht.ne', sum_smul]
    simp only [smul_sub, sum_sub_distrib]
  apply le_of_mul_le_mul_left _ ht
  rw [← norm_smul_of_nonneg ht.le, he, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro i _
  rw [norm_smul_of_nonneg (hw i)]
  exact mul_le_mul_of_nonneg_left (hv i) (hw i)

/-- Theorem 12(a.i), Eq. (23). Each perturbed estimate stays within the original diameter plus two
shift radii. -/
theorem shifted_diameter (w : ι → ℝ) (v b : ι → E) {D r : ℝ}
    (hw : ∀ i, 0 ≤ w i) (ht : 0 < ∑ i, w i)
    (hd : ∀ i j, ‖b i - b j‖ ≤ D) (hr : ∀ i, ‖v i - b i‖ ≤ r) (i : ι) :
    ‖v i - bary w v‖ ≤ D + 2 * r := by
  apply bary_radius _ _ _ hw ht
  intro j
  rw [show v i - v j = (v i - b i) + (b i - b j) - (v j - b j) by abel]
  refine (norm_sub_le _ _).trans ?_
  linarith [norm_add_le (v i - b i) (b i - b j), hr i, hr j, hd i j]

/-- Theorem 12(a.i), Eqs. (22)–(23). Actual brackets may use a tighter inherited envelope than
Bennett's. -/
theorem mass_prices {l u a θ : ℝ} (hl : 0 < l) (hlu : l ≤ u) (ha : 0 ≤ a)
    (ht : 0 ≤ θ) (h1 : θ ≤ 1) (hw : u ≤ exp (2 * (sinh θ - θ)) * l) :
    delta l u a ≤ 0.21 * θ ^ 3 * (l / (l + a)) ∧ share u a ≤ 1.42 * (l / (l + a)) := by
  have hu := hl.trans_le hlu
  have he := hw.trans (mul_le_mul_of_nonneg_right (Small.exp_width ht h1 le_rfl) hl.le)
  have h3 := pow_le_one₀ ht h1 (n := 3)
  constructor
  · calc
      _ ≤ (0.42 * θ ^ 3 * l) / (2 * (l + a)) := by
        unfold delta
        exact div_le_div₀ (by positivity) (by linarith) (by positivity) (by linarith)
      _ = _ := by field_simp; ring
  · rw [share, ← mul_div_assoc]
    exact div_le_div₀ (by positivity) (by nlinarith) (by positivity) (by linarith)

omit [NormedSpace ℝ E]

variable [DecidableEq ι]

def totalCost (k : ι → Mode) (l u e : ι → ℝ) (M : ℝ) (v : ι → E) (A : E) :=
  ∑ i, eta (k i) (l i) (u i) (others l i) (e i) M (v i) A

/-- Theorem 12(a.i), Eq. (23). Per-node width and diameter assumptions need only hold on the closed
portion. Exact nodes take no part in the estimated error. -/
theorem aggregate [Nonempty ι] (k : ι → Mode) (l u e : ι → ℝ) (M : ℝ) (v : ι → E) (A : E)
    {θ D B : ℝ} (ht : 0 ≤ θ) (h1 : θ ≤ 1) (hd : 0 ≤ D) (hb : 0 ≤ B)
    (hl : ∀ i, 0 < l i) (hk : ∀ i, k i ≠ .pruned)
    (hc : ∀ i, k i = .closed → l i ≤ u i ∧ u i ≤ exp (2 * (sinh θ - θ)) * l i ∧
      ‖v i - A‖ ≤ D ∧ e i ≤ B) :
    totalCost k l u e M v A ≤ 0.21 * θ ^ 3 * D + 1.42 * B := by
  let S := ∑ i, l i
  let price := 0.21 * θ ^ 3 * D + 1.42 * B
  have hS : 0 < S := sum_pos (fun i _ ↦ hl i) univ_nonempty
  have hp : 0 ≤ price := by unfold price; positivity
  have hs : ∑ i, price * (l i / S) = price := by
    rw [← mul_sum, ← sum_div, show ∑ i, l i = S from rfl, div_self hS.ne', mul_one]
  refine le_trans ?_ hs.le
  apply sum_le_sum
  intro i _
  cases hki : k i with
  | pruned => exact False.elim (hk i hki)
  | exactNode => rw [eta]; exact mul_nonneg hp (div_nonneg (hl i).le hS.le)
  | closed =>
    obtain ⟨hlu, hw, hv, he⟩ := hc i hki
    have ha := others_nonneg (fun j ↦ (hl j).le) i
    obtain ⟨hdp, hπ⟩ := mass_prices (hl i) hlu ha ht h1 hw
    rw [split_total l i] at hdp hπ
    have h₀ := (delta_bounds (hl i) hlu ha).1
    have hπ₀ := (share_unit ((hl i).trans_le hlu) ha).1
    rw [eta]
    refine (add_le_add (mul_le_mul_of_nonneg_left hv h₀)
      (mul_le_mul_of_nonneg_left he hπ₀)).trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_right hdp hd)
      (mul_le_mul_of_nonneg_right hπ hb)).trans_eq ?_
    unfold price S; ring

/- Bounds are applied to the actual `eta` of a mixed closed/exact frontier.
The local inputs below are respectively `zero_cost`, `first_cost` and
`spread_cost`, with `shifted_diameter` for the perturbed means. -/
section Orders
variable [Nonempty ι] (k : ι → Mode) (l u e : ι → ℝ) (M : ℝ) (v : ι → E) (A : E)
    {θ D s : ℝ} (ht : 0 ≤ θ) (h1 : θ ≤ 1) (hd : 0 ≤ D) (hs : 0 ≤ s)
    (hl : ∀ i, 0 < l i) (hk : ∀ i, k i ≠ .pruned)
    (hw : ∀ i, k i = .closed → l i ≤ u i ∧ u i ≤ exp (2 * (sinh θ - θ)) * l i)
include ht h1 hd hs hl hk hw

/-- Theorem 12(a.i), Eq. (23). Sum the order-zero prices with coefficient `7/4`. -/
theorem order_zero (hc : ∀ i, k i = .closed → ‖v i - A‖ ≤ D ∧ e i ≤ s * sinh θ) :
    totalCost k l u e M v A ≤ 1 / 4 * D * θ ^ 3 + 7 / 4 * s * θ := by
  have h := aggregate k l u e M v A ht h1 hd
    (mul_nonneg hs (sinh_nonneg_iff.mpr ht)) hl hk (fun i hi ↦
      ⟨(hw i hi).1, (hw i hi).2, hc i hi⟩)
  linarith [Node.zero_cost hs ht h1, mul_nonneg hd (pow_nonneg ht 3), mul_nonneg hs ht]

/-- Theorem 12(a.i), Eq. (23). Sum the order-one prices with coefficient `6/5`. -/
theorem order_one (hc : ∀ i, k i = .closed → ‖v i - A‖ ≤ D + 2 * s * θ ∧
    e i ≤ 0.5345 * s * θ ^ 2) :
    totalCost k l u e M v A ≤ 1 / 4 * D * θ ^ 3 + 6 / 5 * s * θ ^ 2 := by
  have h := aggregate k l u e M v A ht h1
    (show 0 ≤ D + 2 * s * θ by positivity) (show 0 ≤ 0.5345 * s * θ ^ 2 by positivity)
    hl hk (fun i hi ↦ ⟨(hw i hi).1, (hw i hi).2, hc i hi⟩)
  linarith [mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht h1 (show 2 ≤ 4 by norm_num)) hs,
    mul_nonneg hd (pow_nonneg ht 3), mul_nonneg hs (sq_nonneg θ)]

/-- Theorem 12(a.i), Eq. (23). Sum the spread-sensitive order-zero prices with coefficient three. -/
theorem order_spread {q : ℝ} (hq : 0 ≤ q)
    (hc : ∀ i, k i = .closed → ‖v i - A‖ ≤ D ∧ e i ≤ 2.096 * s * q) :
    totalCost k l u e M v A ≤ 1 / 4 * D * θ ^ 3 + 3 * s * q := by
  have h := aggregate k l u e M v A ht h1 hd (show 0 ≤ 2.096 * s * q by positivity)
    hl hk (fun i hi ↦ ⟨(hw i hi).1, (hw i hi).2, hc i hi⟩)
  linarith [mul_nonneg hd (pow_nonneg ht 3), mul_nonneg hs hq]
end Orders

/-- Theorem 12(a.ii), Eq. (24). The half-diameter spread gives a translation-invariant
half-budget condition, without division by a possibly zero diameter. -/
theorem bounded_rate (r : ℕ) {z D s a θ ε : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ θ)
    (h : z ≤ 1 / 4 * D * θ ^ 3 + a * s * θ ^ (r + 1)) (hs : s ≤ D / 2)
    (hd : D * θ ^ 3 ≤ 2 * ε) (he : a * D * θ ^ (r + 1) ≤ ε) : z ≤ ε := by
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs ha) (pow_nonneg ht (r+1))]

/-- Theorem 12(a.ii), Eq. (24). Substituting the Lipschitz spread gains one power of the score
scale. -/
theorem lipschitz_rate (r : ℕ) {z D s L R β a θ ε : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ θ) (hb : 0 < β)
    (h : z ≤ 1 / 4 * D * θ ^ 3 + a * s * θ ^ (r + 1)) (hs : s ≤ L * (θ * R / β) / 2)
    (hd : D * θ ^ 3 ≤ 2 * ε) (he : a * L * R * θ ^ (r + 2) ≤ ε * β) : z ≤ ε := by
  have hc : a * (L * (θ * R / β) / 2) * θ ^ (r + 1) ≤ ε / 2 := by
    rw [show r + 2 = (r + 1) + 1 from rfl, pow_succ] at he
    field_simp
    linarith
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs ha) (pow_nonneg ht (r+1))]

/-- Definition 5.1; Theorem 12(a.ii), Eq. (25). With a maximum occupancy, this is a sufficient
condition only. -/
theorem depth_sufficient {n b L t : ℕ} (hb : 0 < b) (hcover : n ≤ b * 2 ^ L)
    (hsize : b * 2 ^ t ≤ n) : t ≤ L := by
  have h := Nat.le_of_mul_le_mul_left (hsize.trans hcover) hb
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h

/-- Definition 5.1; Theorem 12(a.ii), Eq. (25). Equal full leaves turn the sufficient count into an
equivalence. -/
theorem balanced_depth {b L t : ℕ} (hb : 0 < b) : t ≤ L ↔ b * 2 ^ t ≤ b * 2 ^ L := by
  exact ⟨fun h ↦ Nat.mul_le_mul_left b (Nat.pow_le_pow_right (by norm_num) h),
    depth_sufficient hb le_rfl⟩

end CertifiedAttention.Frontier
