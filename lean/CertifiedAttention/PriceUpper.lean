module

public import CertifiedAttention.PriceScale

/-!
# The upper envelope for arbitrary node prices

Scale up the candidate cost by a constant independent of the tariff.
Round the two resolutions separately. If either exceeds the available
height, the dense scan fits the same budget.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Price
open Real Resolution RegularGrid CertifiedAttention.Lattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d s b a r G : ℕ} {W price ε δ M R L β x : ℝ}

def expense (d r a G : ℕ) (rand : Bool) (price ε : ℝ) :=
  rate d (r+1) (exponent rand d a) (vol d G) price ε

def inflateCost (d r : ℕ) (rand : Bool) (M L R β δ : ℝ) :=
  max 1 ((constant d r β M L R)^(2*d)/confidence rand δ^d)

def upper (d r : ℕ) (rand : Bool) (M L R β δ : ℝ) :=
  3 * vol d 1 * inflateCost d r rand M L R β δ

theorem conf_pos (rand : Bool) (hδ : 0 < δ) : 0 < confidence rand δ := by
  cases rand <;> simp [confidence,hδ]

theorem stretch (hd : 0 < d) (hs : 0 < s) (hp : 1 ≤ price) (he : 0 < ε) (he' : ε < 1)
    (hw : 0 < W) (hg : 1 ≤ gate d s b price ε W) (hx : 1 ≤ x) :
    x ≤ gate d s b price ε (x*W) :=
  (le_mul_of_one_le_right (by linarith : 0 ≤ x) hg).trans
    (gate_grow hs hw hp he hx ((pow_lt_one₀ he.le he' (by omega : 2*d ≠ 0)).trans_le hg))

theorem scale_cells (hd : 0 < d) (hp : 1 ≤ price) (hW : 1 ≤ W) :
    ∃ t j : ℕ, coarseSize price W ≤ vol d t ∧ W ≤ vol d j ∧
      vol d t ≤ vol d 1*W ∧ vol d j ≤ vol d 1*W ∧
      nodeCost d t price ≤ vol d 1*W := by
  have hm : 1 ≤ coarseSize price W := le_max_left _ _
  have hw : 0 < W := by linarith
  have hp' : 0 < price := by linarith
  have hcv : coarseSize price W ≤ W := max_le hW (div_le_self hw.le hp)
  obtain ⟨j,h₁,h₂,_⟩ := levels d hd hW
  obtain ⟨t,h₃,h₄,h₅⟩ := levels d hd hm
  refine ⟨t,j,h₃,h₁,h₄.trans (mul_le_mul_of_nonneg_left hcv (vol_pos _ _).le),h₂,?_⟩
  rw [nodeCost]
  split
  next => exact mul_nonneg (vol_pos _ _).le hw.le
  next h =>
    have hmax : 1 < W/price := (lt_max_iff.mp (h₅.resolve_left h)).resolve_left (lt_irrefl _)
    rw [coarseSize,max_eq_right hmax.le] at h₄
    exact (mul_le_mul_of_nonneg_right h₄ hp'.le).trans_eq (by field_simp)

theorem upper_bound (rand : Bool) (r G : ℕ) (q : Game.Query d) (hd : 0 < d) (ha : a ≤ 1)
    (hr : 0 ≤ R) (hb : 0 ≤ β) (hm : 0 ≤ M) (hl : 0 ≤ L)
    (hq : R * ‖q‖ ≤ β) (hp : 1 ≤ price) (he : 0 < ε) (he' : ε < 1) (hδ : 0 < δ) :
    attainable rand (Game.data r R) (fee price) (values (E:=E) (g:=2^G) a M L R)
      (Game.targetValue R q) ε δ
      (upper d r rand M L R β δ * expense d r a G rand price ε) := by
  let X := expense d r a G rand price ε
  let k := inflateCost d r rand M L R β δ
  let W := k*X
  have hx : 1 ≤ X := rate_one _ _ _ (vol_one _ _) hp he he'.le
  have hp' : 0 < price := by linarith
  have hk : 1 ≤ k := le_max_left _ _
  have hw : 1 ≤ W := one_le_mul_of_one_le_of_one_le hk hx
  change attainable _ _ _ _ _ _ _ (upper d r rand M L R β δ * X)
  rw [show upper d r rand M L R β δ * X = 3*(vol d 1*W) by
    unfold upper W k; ring]
  have hv := vol_one d 1
  have ha' : 0 < X := by linarith
  have hw' : 0 < W := by linarith
  by_cases small : vol d G ≤ vol d 1 * W
  · exact mono (Price.exact _ _ _ _ he.le hδ.le) (by linarith [vol_pos d G])
  have hh : X < vol d G := lt_of_le_of_lt
    ((le_mul_of_one_le_left ha'.le hk).trans (le_mul_of_one_le_left hw'.le hv))
    (lt_of_not_ge small)
  have hg : 1 ≤ gate d (r+1) (exponent rand d a) price ε X :=
    ((rate_le hd (Nat.succ_pos r) ha'.le hp' he he').mp (le_refl X)).resolve_left hh.not_ge
  obtain ⟨t,j,hN,hP,h₁,h₂,h₃⟩ := scale_cells hd hp hw
  have ht : t ≤ G := le_of_not_gt fun h ↦ small ((vol_monotone d h.le).trans h₁)
  have hj : j ≤ G := le_of_not_gt fun h ↦ small ((vol_monotone d h.le).trans h₂)
  refine mono (level rand r q hd ha hr hb hm hl hq hp ht hj he ?_) (by linarith)
  rw [capacity_test rand hd hδ,← div_le_iff₀ (pow_pos (conf_pos rand hδ) d)]
  have hc := stretch hd (Nat.succ_pos r) hp he he' ha' hg hk
  exact (le_max_right _ _).trans (hc.trans (capacity_mono _ _ _ _
    (show 0 ≤ coarseSize price W from zero_le_one.trans (le_max_left _ _)) hw'.le hN hP))

end CertifiedAttention.Price
