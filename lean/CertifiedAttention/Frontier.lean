module

public import CertifiedAttention.ValueEscape

/-!
# Theorem 11(ii–iii) · Eq. (22)

The true mass `z` lies in `[l, u]`, `a` sums the other lower masses and `Z` is the true total.
The true and predicted means are `μ` and `v`, with aggregate prediction `A`. The proof derives
both share bounds from the mass intervals.
-/

@[expose] public section
noncomputable section
namespace CertifiedAttention.Frontier
open Finset Real

def share (z a : ℝ) := z / (z + a)
def delta (l u a : ℝ) := (u - l) / (u + l + 2 * a)
def minimax (l u a : ℝ) := (2 * u * l + a * (u + l)) / (u + l + 2 * a)

section Scalar
variable {l u a z Z : ℝ}

/-- Theorem 11(ii). A share increases in its own mass and decreases in the remaining mass. -/
theorem share_mono {x y b : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hb : 0 ≤ b) (hba : b ≤ a) :
    share x a ≤ share y b := by
  have ha := hb.trans hba
  have hy := hx.trans_le hxy
  rw [share, share, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul hxy hba hb hy.le]

/-- Theorem 11(iii). A normalized mass lies in the unit interval. -/
theorem share_unit (hz : 0 < z) (ha : 0 ≤ a) : 0 ≤ share z a ∧ share z a ≤ 1 := by
  unfold share
  constructor
  · positivity
  · rw [div_le_iff₀ (by positivity)]; linarith

/-- Theorem 11(iii), Eq. (22). The relative mass price is nonnegative and no larger than the upper
share. -/
theorem delta_bounds (hl : 0 < l) (hlu : l ≤ u) (ha : 0 ≤ a) :
    0 ≤ delta l u a ∧ delta l u a ≤ share u a := by
  have hu := hl.trans_le hlu
  rw [delta, share]
  constructor
  · exact div_nonneg (sub_nonneg.mpr hlu) (by positivity)
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- Theorem 11(ii), Eq. (22). Both endpoints pay the same normalized discrepancy. -/
theorem equalize (hl : 0 < l) (hlu : l ≤ u) (ha : 0 ≤ a) :
    minimax l u a - l = delta l u a * (l + a) ∧
    u - minimax l u a = delta l u a * (u + a) := by
  have hu := hl.trans_le hlu
  unfold minimax delta
  constructor <;> field_simp <;> ring

/-- Theorem 11(ii), Eq. (22). No other weight lowers the common endpoint penalty. -/
theorem minimax_optimal (hl : 0 < l) (hlu : l ≤ u) (ha : 0 ≤ a) (w : ℝ) :
    delta l u a ≤ max (|l - w| / (l + a)) (|u - w| / (u + a)) := by
  have hu := hl.trans_le hlu
  obtain ⟨h₁, h₂⟩ := equalize hl hlu ha
  rcases le_total (minimax l u a) w with h | h
  · refine le_max_of_le_left ((le_div_iff₀ (by positivity)).mpr ?_)
    linarith [neg_le_abs (l - w)]
  · refine le_max_of_le_right ((le_div_iff₀ (by positivity)).mpr ?_)
    linarith [le_abs_self (u - w)]

/-- Theorem 11(iii), Eq. (22). The minimax mass stays bounded even for arbitrarily large upper
brackets. -/
theorem minimax_safety (hl : 0 < l) (hlu : l ≤ u) (ha : 0 ≤ a) :
    l ≤ minimax l u a ∧ minimax l u a ≤ u ∧ minimax l u a ≤ 2 * l + a := by
  have hu := hl.trans_le hlu
  obtain ⟨h₁, h₂⟩ := equalize hl hlu ha
  obtain ⟨hd, hd'⟩ := delta_bounds hl hlu ha
  have hle := hd'.trans (share_unit hu ha).2
  refine ⟨sub_nonneg.mp (h₁.trans_ge (by positivity)), sub_nonneg.mp (h₂.trans_ge (by positivity)), ?_⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ l + a by positivity)]

/-- Theorem 11(ii), Eq. (22). The endpoint price applies to every interior mass as well. -/
theorem minimax_gap (hl : 0 < l) (hlz : l ≤ z) (hzu : z ≤ u) (ha : 0 ≤ a)
    (ht : z + a ≤ Z) : |z - minimax l u a| ≤ delta l u a * Z := by
  have hlu := hlz.trans hzu
  obtain ⟨h₁, h₂⟩ := equalize hl hlu ha
  obtain ⟨hd, hd'⟩ := delta_bounds hl hlu ha
  have hle := hd'.trans (share_unit (hl.trans_le hlu) ha).2
  refine (abs_le.mpr ⟨?_, ?_⟩).trans (mul_le_mul_of_nonneg_left ht hd)
  · nlinarith [mul_nonneg hd (sub_nonneg.mpr hlz)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hzu)]

/-- Theorem 11(ii). Charge the true node mass to its computable upper share. -/
theorem local_share_bound (hz : 0 < z) (hu : z ≤ u) (ha : 0 ≤ a) (ht : z + a ≤ Z) :
    z ≤ share u a * Z := by
  have hZ : 0 < Z := (by positivity : 0 < z + a).trans_le ht
  have h := share_mono hz hu ha (a := Z - z) (by linarith)
  rw [share, show z + (Z - z) = Z by ring] at h
  exact (div_le_iff₀ hZ).mp h
end Scalar

section Finite
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def others (f : ι → ℝ) (i : ι) : ℝ := ∑ j ∈ univ.erase i, f j

/-- Theorem 11(ii). Split the total mass into a node and its complement. -/
theorem split_total (z : ι → ℝ) (i : ι) : z i + others z i = ∑ j, z j :=
  add_sum_erase _ _ (mem_univ i)

/-- Theorem 11(ii). The complementary mass is nonnegative. -/
theorem others_nonneg {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (i : ι) : 0 ≤ others f i :=
  sum_nonneg (fun j _ ↦ hf j)

/-- Theorem 11(ii). Summing the other node brackets preserves their order. -/
theorem others_mono {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) (i : ι) : others f i ≤ others g i :=
  sum_le_sum (fun j _ ↦ h j)

/-- Theorem 11(ii–iii). Opposite choices of endpoint for node and complement bracket the true share. -/
theorem mass_brackets (l z u : ι → ℝ) (hl : ∀ i, 0 < l i)
    (hlz : ∀ i, l i ≤ z i) (hzu : ∀ i, z i ≤ u i) (i : ι) :
    share (l i) (others u i) ≤ z i / (∑ j, z j) ∧
    z i / (∑ j, z j) ≤ share (u i) (others l i) := by
  rw [← split_total z i]
  exact ⟨share_mono (hl i) (hlz i) (others_nonneg (fun j ↦ (hl j).le.trans (hlz j)) i)
      (others_mono hzu i),
    share_mono ((hl i).trans_le (hlz i)) (hzu i)
      (others_nonneg (fun j ↦ (hl j).le) i) (others_mono hlz i)⟩
end Finite

inductive Mode where
  | exactNode | closed | pruned

def weight (k : Mode) (l z u a : ℝ) := match k with
  | .exactNode => z
  | .closed => minimax l u a
  | .pruned => 0

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def pred (k : Mode) (μ v : E) := match k with
  | .exactNode => μ
  | .closed => v
  | .pruned => v

/-- Theorem 11(ii). On a pruned node `v` and `e` are the arithmetic mean and its order-zero
error. On a closed node they can be any certified mean and error. -/
def eta (k : Mode) (l u a e M : ℝ) (v A : E) := match k with
  | .exactNode => 0
  | .closed => delta l u a * ‖v - A‖ + share u a * e
  | .pruned => share u a * min (‖v - A‖ + e) (‖A‖ + M)

/-- Theorem 11(ii). Bound one exact, closed or pruned contribution after subtracting the estimated
balance. -/
theorem node_bound (k : Mode) {l z u a Z e M : ℝ} (μ v A : E)
    (hl : 0 < l) (hlz : l ≤ z) (hzu : z ≤ u) (ha : 0 ≤ a) (ht : z + a ≤ Z)
    (he : k ≠ .exactNode → ‖v - μ‖ ≤ e) (hm : ‖μ‖ ≤ M) :
    ‖z • (A - μ) - weight k l z u a • (A - pred k μ v)‖ ≤ Z * eta k l u a e M v A := by
  have hz := hl.trans_le hlz
  have hπ := local_share_bound hz hzu ha ht
  cases k with
  | exactNode => simp [weight, pred, eta]
  | closed =>
    have h := he (by intro h; cases h)
    rw [weight, pred, eta, show z • (A - μ) - minimax l u a • (A - v) =
        (z - minimax l u a) • (A - v) + z • (v - μ) by module]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, norm_smul_of_nonneg hz.le, norm_sub_rev A v]
    calc
      _ ≤ delta l u a * Z * ‖v - A‖ + (share u a * Z) * e :=
        add_le_add (mul_le_mul_of_nonneg_right (minimax_gap hl hlz hzu ha ht) (norm_nonneg _))
          (mul_le_mul hπ h (norm_nonneg _) (hz.le.trans hπ))
      _ = _ := by ring
  | pruned =>
    have h := he (by intro h; cases h)
    have hmin : ‖A - μ‖ ≤ min (‖v - A‖ + e) (‖A‖ + M) := by
      apply le_min
      · rw [norm_sub_rev v A]
        rw [show A - μ = (A - v) + (v - μ) by abel]
        exact (norm_add_le _ _).trans (add_le_add_right h _)
      · exact (norm_sub_le _ _).trans (add_le_add_right hm _)
    rw [weight, zero_smul, sub_zero, norm_smul_of_nonneg hz.le, eta]
    exact (mul_le_mul hπ hmin (norm_nonneg _) (hz.le.trans hπ)).trans_eq (by ring)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def weights (k : ι → Mode) (l z u : ι → ℝ) (i : ι) := weight (k i) (l i) (z i) (u i) (others l i)

def output (k : ι → Mode) (l z u : ι → ℝ) (μ v : ι → E) :=
  bary (weights k l z u) (fun i ↦ pred (k i) (μ i) (v i))

/-- Theorem 11(ii). Any mixed frontier with nonzero estimated total mass. Exact, closed and pruned
nodes use their respective branches, and the true output is normalized by the *true* sum, not the
sum of estimated masses. -/
theorem certificate [Nonempty ι] (k : ι → Mode) (l z u e : ι → ℝ) (μ v : ι → E) (M : ℝ)
    (hl : ∀ i, 0 < l i) (hlz : ∀ i, l i ≤ z i) (hzu : ∀ i, z i ≤ u i)
    (he : ∀ i, k i ≠ .exactNode → ‖v i - μ i‖ ≤ e i) (hm : ∀ i, ‖μ i‖ ≤ M)
    (hw : (∑ i, weights k l z u i) ≠ 0) :
    ‖output k l z u μ v - bary z μ‖ ≤
      ∑ i, eta (k i) (l i) (u i) (others l i) (e i) M (v i) (output k l z u μ v) := by
  let A := output k l z u μ v
  let w := weights k l z u
  let b (i : ι) := pred (k i) (μ i) (v i)
  let Z := ∑ i, z i
  have hz : 0 < Z := sum_pos (fun i _ ↦ (hl i).trans_le (hlz i)) univ_nonempty
  have hs : ∑ i, w i • (A - b i) = 0 := bary_balance w b hw
  have heq : Z • (A - bary z μ) = ∑ i, (z i • (A - μ i) - w i • (A - b i)) := by
    rw [sum_sub_distrib, hs, sub_zero, smul_sub, bary, smul_inv_smul₀ hz.ne']
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, Z]
  apply le_of_mul_le_mul_left _ hz
  rw [← norm_smul_of_nonneg hz.le, heq, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro i _
  exact node_bound (k i) _ _ _ (hl i) (hlz i) (hzu i) (others_nonneg (fun j ↦ (hl j).le) i)
    ((add_le_add_right (others_mono hlz i) _).trans_eq (split_total z i)) (he i) (hm i)

end CertifiedAttention.Frontier
