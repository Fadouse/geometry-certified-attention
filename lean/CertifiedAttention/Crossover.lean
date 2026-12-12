module

public import CertifiedAttention.Symmetry
public import CertifiedAttention.Necessity
public import CertifiedAttention.Pruning

/-!
# Theorem 12(b.iv) · Eq. (31)

The global and leaf row counts are `g^d` and `a^d`. Their side-length ratio `g/a` is dyadic.
The lower price and upper resolution use the projected score scale `β`, value bound `M` and
tolerance `ε`.
-/

@[expose] public section
noncomputable section
namespace CertifiedAttention.Grid
open Finset Real Frontier

def lowerBase (β M ε : ℝ) := β * M / (4 * √2 * ε)
def cubeRoot (x : ℝ) := x ^ (3 : ℝ)⁻¹
def upperFactor (d : ℕ) (M ε : ℝ) :=
  max (2 * √3 * M / ε) (4 * √(d : ℝ) * cubeRoot (M / ε))

/-- Theorem 12(b.iv), Eq. (31). Cube the real third root in the upper threshold. -/
theorem cubeRoot_pow {x : ℝ} (hx : 0 ≤ x) : cubeRoot x ^ 3 = x := by
  simpa [cubeRoot] using rpow_inv_natCast_pow hx (by norm_num : (3 : ℕ) ≠ 0)

variable {d : ℕ} {a g β M ε σ : ℝ}

/-- Theorem 12(b.iv), Eqs. (29)–(31). The lower threshold forces the local order-zero/pruning price
to be at least twice the tolerance. -/
theorem lower_price (hd : d ≠ 0) (ha : 0 < a) (hg : 0 < g) (hb : 0 ≤ β)
    (he : 0 < ε) (hm : 0 < M) (he' : ε ≤ M / (2 * √2))
    (hn : g ^ d ≤ a ^ d * lowerBase β M ε ^ d)
    (hs : β / 2 * (a / g) ≤ σ) : 2 * ε ≤ min (M * (min σ 1 / √2)) M := by
  have hlo : 0 ≤ lowerBase β M ε := by unfold lowerBase; positivity
  rw [← mul_pow] at hn
  have h := (pow_le_pow_iff_left₀ hg.le (mul_nonneg ha.le hlo) hd).mp hn
  unfold lowerBase at h
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at h
  rw [le_div_iff₀ (by positivity)] at he'
  have hσ : 2 * ε * √2 / M ≤ σ := by
    refine le_trans ?_ hs
    field_simp
    linarith
  have hh : 2 * ε * √2 / M ≤ min σ 1 := le_min hσ ((div_le_iff₀ hm).mpr (by linarith))
  have hr : 1 ≤ √2 := by simp
  rw [div_le_iff₀ hm] at hh
  refine le_min ?_ (by nlinarith)
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith

/-- Theorem 12(b.iv), Eq. (29). A price at least twice the tolerance leaves at most half the mass
unpaid. -/
theorem half_mass {x c : ℝ} (he : 0 < ε) (hp : 2 * ε ≤ c) (hx : x ≤ ε / c) : x ≤ 1 / 2 :=
  hx.trans ((div_le_iff₀ (by linarith : 0 < c)).mpr (by linarith))

/-- Theorem 12(b.iv), Eqs. (29)–(31). Instantiate the non-exact mass certificate at the lattice
threshold. -/
theorem lattice_necessity {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    (k : ι → Mode) (l z u e : ι → ℝ) (v : ι → E) (A : E) (cold : Finset ι)
    (hd : d ≠ 0) (ha : 0 < a) (hg : 0 < g) (hb : 0 ≤ β)
    (he : 0 < ε) (hm : 0 < M) (he' : ε ≤ M / (2 * √2))
    (hn : g ^ d ≤ a ^ d * lowerBase β M ε ^ d) (hs : β / 2 * (a / g) ≤ σ)
    (hl : ∀ i, 0 < l i) (hlz : ∀ i, l i ≤ z i) (hzu : ∀ i, z i ≤ u i)
    (hk : ∀ i, i ∈ cold ↔ k i ≠ .exactNode)
    (hf : ∀ i ∈ cold, M * (min σ 1 / √2) ≤ e i) (ht : totalCost k l u e M v A ≤ ε) :
    ∑ i ∈ cold, z i / (∑ j, z j) ≤ 1 / 2 := by
  have hp := lower_price hd ha hg hb he hm he' hn hs
  have hc : 0 < min σ 1 / √2 := by
    have hmp : 0 < M * (min σ 1 / √2) := (by positivity : 0 < 2 * ε).trans_le
      (hp.trans (min_le_left _ _))
    exact pos_of_mul_pos_right hmp hm.le
  exact half_mass he hp (necessity k l z u e v A cold hm hc hm hl hlz hzu hk hf ht)

/-- Theorem 12(b.iv), Eq. (31). The least dyadic resolution is within a factor of two, also at depth
zero. -/
theorem dyadic {x : ℝ} {L : ℕ} (h : x ≤ (2 : ℝ) ^ L) :
    ∃ t ≤ L, x ≤ (2 : ℝ) ^ t ∧ (2 : ℝ) ^ t < 2 * max 1 x := by
  have hex : ∃ t : ℕ, x ≤ (2 : ℝ) ^ t := ⟨L, h⟩
  refine ⟨Nat.find hex, Nat.find_min' hex h, Nat.find_spec hex, ?_⟩
  cases ht : Nat.find hex with
  | zero => rw [pow_zero]; linarith [le_max_left (1 : ℝ) x]
  | succ t =>
    have hh := lt_of_not_ge (Nat.find_min hex (show t < Nat.find hex by omega))
    rw [pow_succ]; linarith [le_max_right (1 : ℝ) x]

/-- Theorem 12(b.iv), Eq. (31). Above the upper threshold a sufficiently fine dyadic depth exists in
the tree. -/
theorem upper_resolution {L : ℕ} (hd : d ≠ 0) (ha : 0 < a) (hg : g = a * (2 : ℝ) ^ L)
    (hb : 0 ≤ β) (he : 0 < ε) (hm : 0 < M)
    (hn : a ^ d * (β * upperFactor d M ε) ^ d ≤ g ^ d) :
    ∃ t ≤ L, β * upperFactor d M ε ≤ (2 : ℝ) ^ t ∧
      (2 : ℝ) ^ t < 2 * max 1 (β * upperFactor d M ε) := by
  have hy : 0 < upperFactor d M ε := lt_of_lt_of_le (by positivity : 0 < 2 * √3 * M / ε)
    (le_max_left _ _)
  rw [hg, ← mul_pow] at hn
  apply dyadic
  exact le_of_mul_le_mul_left ((pow_le_pow_iff_left₀ (by positivity) (by positivity) hd).mp hn) ha

/-- Theorem 12(b.iv), Eqs. (23), (31). The chosen depth satisfies the radius, cubic and score-spread
conditions. -/
theorem resolved_bounds {t : ℕ} (hb : 0 ≤ β) (he : 0 < ε) (hm : ε ≤ M)
    (ht : β * upperFactor d M ε ≤ (2 : ℝ) ^ t) :
    let θ := 4 * √(d : ℝ) * β / (2 : ℝ) ^ t
    θ ≤ 1 ∧ M * θ ^ 3 ≤ ε ∧ β / (2 : ℝ) ^ t / √3 ≤ ε / (6 * M) := by
  let θ := 4 * √(d : ℝ) * β / (2 : ℝ) ^ t
  have hM := he.trans_le hm
  have h₁ := (mul_le_mul_of_nonneg_left (le_max_left _ _) hb).trans ht
  have h₂ := (mul_le_mul_of_nonneg_left (le_max_right _ _) hb).trans ht
  have hθ : 0 ≤ θ := by unfold θ; positivity
  have hc : θ * cubeRoot (M / ε) ≤ 1 := by
    unfold θ
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    unfold upperFactor at ht
    linarith
  have hr : 0 ≤ cubeRoot (M / ε) := by unfold cubeRoot; positivity
  have hc' := pow_le_pow_left₀ (mul_nonneg hθ hr) hc 3
  rw [mul_pow, cubeRoot_pow (by positivity), one_pow, ← mul_div_assoc,
    div_le_iff₀ he, one_mul] at hc'
  refine ⟨?_, (mul_comm _ _).le.trans hc', ?_⟩
  · have hpow := le_of_mul_le_mul_right (hc'.trans (hm.trans_eq (one_mul M).symm)) hM
    exact (pow_le_pow_iff_left₀ hθ zero_le_one (by decide : 3 ≠ 0)).mp (by simpa using hpow)
  · rw [← mul_div_assoc, div_le_iff₀ he] at h₁
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have heq : 2 * √3 * √3 = 6 := by nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    linarith [mul_le_mul_of_nonneg_right h₁ (sqrt_nonneg 3),
      congrArg (fun z ↦ β * M * z) heq]

/-- Theorem 12(b.iv), Eqs. (23), (31). At that depth the spread-sensitive certificate fits the error
budget. -/
theorem upper_certificate {t : ℕ} {η : ℝ} (hb : 0 ≤ β) (he : 0 < ε) (hm : ε ≤ M)
    (ht : β * upperFactor d M ε ≤ (2 : ℝ) ^ t)
    (hs : σ ≤ β / (2 : ℝ) ^ t / √3)
    (hcost : η ≤ 1 / 4 * (2 * M) * (4 * √(d : ℝ) * β / (2 : ℝ) ^ t) ^ 3 + 3 * M * σ) :
    η ≤ ε := by
  obtain ⟨_, hθ, hσ⟩ := resolved_bounds hb he hm ht
  have hh := (le_div_iff₀ (by linarith : 0 < 6 * M)).mp (hs.trans hσ)
  linarith

/-- Theorem 12(b.iv), Eq. (31). Convert the least dyadic resolution to the claimed evaluation count. -/
theorem evaluation_count {t : ℕ} {x : ℝ} (hd : d ≠ 0) (hx : 0 ≤ x)
    (ht : (2 : ℝ) ^ t < 2 * max 1 x) :
    (2 : ℝ) ^ (d * t + 1) - 1 < 2 ^ (d + 1) * max 1 (x ^ d) := by
  have h := (pow_lt_pow_iff_left₀ (by positivity) (by positivity) hd).mpr ht
  have hh : (max 1 x) ^ d = max 1 (x ^ d) := by
    rcases le_total x 1 with he | he
    · rw [max_eq_left he, max_eq_left (pow_le_one₀ hx he), one_pow]
    · rw [max_eq_right he, max_eq_right (one_le_pow₀ he)]
  rw [mul_pow, hh] at h
  rw [pow_succ, mul_comm d t, pow_mul, pow_succ]
  linarith

/-- Theorem 12(b.iv), Eq. (31). `d³ ≤ (0.8 M/ε)⁴` is the fourth-power version of the paper's
small-tolerance hypothesis. Compare sixth powers to remove both roots. -/
theorem small_base {x : ℝ} (hx : 0 < x) (h : (d : ℝ) ^ 3 ≤ (0.8 * x) ^ 4) :
    4 * √(d : ℝ) * cubeRoot x ≤ 2 * √3 * x := by
  have hr : 0 ≤ cubeRoot x := by unfold cubeRoot; positivity
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (6 : ℕ) ≠ 0)).mp
  have he (y : ℝ) (hy : 0 ≤ y) : √y ^ 6 = y ^ 3 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, sq_sqrt hy]
  have hc : cubeRoot x ^ 6 = x ^ 2 := by
    rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, cubeRoot_pow hx.le]
  simp only [mul_pow, he _ (Nat.cast_nonneg _), he _ (by norm_num : (0 : ℝ) ≤ 3), hc]
  linarith [mul_le_mul_of_nonneg_right h (sq_nonneg x), pow_nonneg hx.le 6]

/-- Theorem 12(b.iv), Eq. (31). In the small-tolerance regime the upper base is `8√6` times the
lower one. -/
theorem base_ratio (he : 0 < ε) (hm : 0 < M)
    (h : (d : ℝ) ^ 3 ≤ (0.8 * (M / ε)) ^ 4) :
    β * upperFactor d M ε = 8 * √6 * lowerBase β M ε := by
  have hb := small_base (div_pos hm he) h
  rw [← mul_div_assoc] at hb
  rw [upperFactor, max_eq_left hb, lowerBase,
    show (6 : ℝ) = 3 * 2 by norm_num, sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
  field_simp; ring

end CertifiedAttention.Grid
