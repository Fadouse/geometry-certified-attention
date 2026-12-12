module

public import CertifiedAttention.Rates

/-!
# Theorem 12(b.i–ii) · Algorithm 2 and Eq. (27)

A prune state records the score bounds `U`, occupancies `m`, and the index `star` of a node
containing a maximizer. Estimated mass may be zero before that node or one of its descendants
is exact.
-/

@[expose] public section
noncomputable section
namespace CertifiedAttention.Frontier
open Finset Real
variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Prune (ι E : Type*) [NormedAddCommGroup E] where
  k : ι → Mode
  l : ι → ℝ
  z : ι → ℝ
  u : ι → ℝ
  e : ι → ℝ
  m : ι → ℝ
  U : ι → ℝ
  μ : ι → E
  v : ι → E
  M : ℝ
  sMax : ℝ
  star : ι
  mode : ∀ i, k i ≠ .closed
  positive : ∀ i, 0 < l i
  bracket : ∀ i, l i ≤ z i ∧ z i ≤ u i
  count : ∀ i, 0 ≤ m i
  cap : ∀ i, u i ≤ m i * exp (U i)
  mean : ∀ i, ‖μ i‖ ≤ M
  pred : ∀ i, ‖v i‖ ≤ M
  maxUpper : sMax ≤ U star
  maxExact : k star = .exactNode → exp sMax ≤ l star

namespace Prune
variable (P : Prune ι E)

def W := weights P.k P.l P.z P.u
def A := output P.k P.l P.z P.u P.μ P.v
def cost := totalCost P.k P.l P.u P.e P.M P.v P.A
def cutoff (ε : ℝ) := log (2 * P.M * (∑ i, P.m i) / ε)

omit [NormedSpace ℝ E] in
/-- Theorem 12(b.i), Algorithm 2. Only exact nodes contribute positive estimated mass in prune mode. -/
theorem weight_nonneg (i : ι) : 0 ≤ P.W i := by
  unfold W weights
  cases h : P.k i with
  | exactNode => exact (P.positive i).le.trans (P.bracket i).1
  | closed => exact (P.mode i h).elim
  | pruned => exact le_rfl

/-- Theorem 12(b.i), Algorithm 2. The normalized estimate remains in the value ball. -/
theorem output_bound (hw : 0 < ∑ i, P.W i) : ‖P.A‖ ≤ P.M := by
  have hp (i : ι) : ‖(0 : E) - Frontier.pred (P.k i) (P.μ i) (P.v i)‖ ≤ P.M := by
    cases P.k i <;> simp only [Frontier.pred, zero_sub, norm_neg] <;>
      first | exact P.mean i | exact P.pred i
  have h := bary_radius P.W _ _ P.weight_nonneg hw hp
  simpa only [zero_sub, norm_neg, A, W, output] using h

omit [NormedSpace ℝ E] in
/-- Theorem 12(b.i), Algorithm 2. The exact maximizer lower-bounds the mass outside every pruned
node. -/
theorem pruned_share {i : ι} (hn : P.k i = .pruned) (hs : P.k P.star = .exactNode)
    {τ : ℝ} (hu : P.U i ≤ P.sMax - τ) :
    share (P.u i) (others P.l i) ≤ P.m i * exp (-τ) := by
  have hne : P.star ≠ i := by intro h; rw [h, hn] at hs; contradiction
  have hother : exp P.sMax ≤ others P.l i := (P.maxExact hs).trans
    (single_le_sum (fun j _ ↦ (P.positive j).le) (mem_erase.mpr ⟨hne, mem_univ _⟩))
  have hp := ((P.positive i).le.trans (P.bracket i).1).trans (P.bracket i).2
  have hden := hother.trans (le_add_of_nonneg_left hp)
  have hm := P.count i
  calc
    _ ≤ P.m i * exp (P.sMax - τ) / exp P.sMax := div_le_div₀ (by positivity)
      ((P.cap i).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hu) hm)) (exp_pos _) hden
    _ = _ := by rw [mul_div_assoc, ← exp_sub, show P.sMax - τ - P.sMax = -τ by ring]

/-- Theorem 12(b.i), Algorithm 2. If all remaining upper scores are cold, the maximizer is exact and
the error is small. -/
theorem all_cold {τ : ℝ} (ht : 0 < τ)
    (hc : ∀ i, P.k i ≠ .exactNode → P.U i ≤ P.sMax - τ) :
    0 < ∑ i, P.W i ∧ P.cost ≤ 2 * P.M * (∑ i, P.m i) * exp (-τ) := by
  have hs : P.k P.star = .exactNode := by
    by_contra h; linarith [P.maxUpper, hc P.star h]
  have hw : 0 < ∑ i, P.W i := by
    refine lt_of_lt_of_le ?_ (single_le_sum (fun j _ ↦ P.weight_nonneg j) (mem_univ P.star))
    rw [W, weights, hs, weight]
    exact (P.positive _).trans_le (P.bracket _).1
  have hm : 0 ≤ P.M := (norm_nonneg _).trans (P.mean P.star)
  refine ⟨hw, ?_⟩
  rw [cost, totalCost, mul_sum, sum_mul]
  apply sum_le_sum
  intro i _
  have hm' := P.count i
  cases h : P.k i with
  | exactNode => rw [eta]; positivity
  | closed => exact (P.mode i h).elim
  | pruned =>
    have hπ := P.pruned_share h hs (hc i (by rw [h]; intro e; cases e))
    have hu := ((P.positive i).trans_le (P.bracket i).1).trans_le (P.bracket i).2
    have hπ₀ := (share_unit hu (others_nonneg (fun j ↦ (P.positive j).le) i)).1
    rw [eta]
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hπ₀).trans ?_
    exact (mul_le_mul hπ (add_le_add_left (P.output_bound hw) _) (by positivity)
      (by positivity)).trans_eq (by ring)

/-- Theorem 12(b.i), Algorithm 2. The logarithmic cutoff makes the total pruning charge at most the
tolerance. -/
theorem pruning_threshold {ε : ℝ} (he : 0 < ε) (hn : ε < 2 * P.M * ∑ i, P.m i)
    (hc : ∀ i, P.k i ≠ .exactNode → P.U i ≤ P.sMax - P.cutoff ε) :
    0 < ∑ i, P.W i ∧ P.cost ≤ ε := by
  have hp : 1 < 2 * P.M * (∑ i, P.m i) / ε := (one_lt_div he).mpr hn
  obtain ⟨hw, h⟩ := P.all_cold (log_pos hp) hc
  refine ⟨hw, h.trans_eq ?_⟩
  have h0 := he.trans hn
  rw [exp_neg, exp_log (zero_lt_one.trans hp), inv_div]
  rw [mul_div_cancel₀ _ h0.ne']

/-- Theorem 12(b.i), Algorithm 2. The contrapositive applies before the first exact leaf as well. -/
theorem selected (i : ι) {ε : ℝ} (he : 0 < ε) (hn : ε < 2 * P.M * ∑ i, P.m i)
    (hnot : ¬(0 < ∑ j, P.W j ∧ P.cost ≤ ε))
    (hbest : ∀ j, P.k j ≠ .exactNode → P.U j ≤ P.U i) : P.sMax - P.cutoff ε < P.U i := by
  by_contra! h
  exact hnot (P.pruning_threshold he hn (fun j hj ↦ (hbest j hj).trans h))

/-- Theorem 12(b.i), Algorithm 2. Every row of a selected node lies within the cutoff plus two local
radii. -/
theorem opened_row (i : ι) {ε s b θ : ℝ} (he : 0 < ε) (hn : ε < 2 * P.M * ∑ j, P.m j)
    (hnot : ¬(0 < ∑ j, P.W j ∧ P.cost ≤ ε))
    (hbest : ∀ j, P.k j ≠ .exactNode → P.U j ≤ P.U i)
    (hu : P.U i ≤ b + θ) (hrow : |s - b| ≤ θ) : P.sMax - P.cutoff ε - 2 * θ < s := by
  linarith [P.selected i he hn hnot hbest, (abs_le.mp hrow).1]
end Prune

omit [DecidableEq ι] in
/-- Theorem 12(b.i). Disjoint opened rows lie in the common score shell. -/
theorem shell_rows (s : ι → ℝ) (opened : Finset ι) {sMax τ Θ : ℝ}
    (h : ∀ i ∈ opened, ∃ θ ≤ Θ, sMax - τ - 2 * θ < s i) :
    opened.card ≤ (univ.filter (fun i ↦ sMax - (τ + 2 * Θ) < s i)).card := by
  apply card_le_card
  intro i hi
  obtain ⟨θ, hθ, hs⟩ := h i hi
  exact mem_filter.mpr ⟨mem_univ _, by linarith⟩

omit [DecidableEq ι] in
/-- Definition 5.4; Theorem 12(b.ii), Eq. (27). Cap regularity is used only at the polar and final
cuts. -/
theorem cap_rows (s : ι → ℝ) (opened : Finset ι) {β sMax τ Δ R h₁ Λ : ℝ} (F : ℝ → ℝ)
    (hb : 0 < β) (hp : β * (1 - h₁) ≤ sMax)
    (ho : ∀ i ∈ opened, sMax - τ - 2 * β * (Δ / R) < s i)
    (hcap : ∀ h, h = h₁ + τ / β + 2 * Δ / R →
      ((univ.filter (fun i ↦ β * (1 - h) ≤ s i)).card : ℝ) ≤ Λ * Fintype.card ι * F h) :
    (opened.card : ℝ) ≤ Λ * Fintype.card ι * F (h₁ + τ / β + 2 * Δ / R) := by
  refine le_trans ?_ (hcap _ rfl)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  have he : β * (1 - (h₁ + τ / β + 2 * Δ / R)) = β * (1 - h₁) - τ - 2 * β * (Δ / R) := by
    rw [div_eq_mul_inv (2 * Δ), div_eq_mul_inv Δ]
    field_simp; ring
  rw [he]; linarith [ho i hi]

end CertifiedAttention.Frontier
