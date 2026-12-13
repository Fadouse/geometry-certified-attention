module

public import CertifiedAttention.PriceForce

/-!
# Inverting the lower bound uniformly over all prices and grid sizes

The multiplication factor for repetition is fixed by confidence. There is
no price in any comparison constant or in the threshold on ε.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Price
open Real Resolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d r s t j a b G : ℕ} {M L R β ε δ price W D x : ℝ} {rand : Bool}

def stretchCost (d : ℕ) (rand : Bool) (β δ : ℝ) :=
  vol d 1 * multiplier rand β δ

theorem choose_lower (hd : 0 < d) (hx : 1 ≤ x) (hp : 1 ≤ price) (hw : 1 ≤ W) :
    ∃ t k, x * coarseSize price W ≤ vol d t ∧
      x * W ≤ vol d (t+k) ∧
      vol d t ≤ (vol d 1*x)*coarseSize price W ∧
      vol d (t+k) ≤ (vol d 1*x)*W := by
  have hc : 1 ≤ coarseSize price W := le_max_left _ _
  have hcw : coarseSize price W ≤ W := max_le hw (div_le_self (by linarith) hp)
  obtain ⟨t,ht,ht',_⟩ := levels d hd (one_le_mul_of_one_le_of_one_le hx hc)
  obtain ⟨j,hj,hj',_⟩ := levels d hd (one_le_mul_of_one_le_of_one_le hx hw)
  rw [← mul_assoc] at ht' hj'
  rcases le_total t j with h|h
  · exact ⟨t,j-t,ht,by rwa [Nat.add_sub_of_le h],ht',by rwa [Nat.add_sub_of_le h]⟩
  · exact ⟨t,0,ht,hj.trans (vol_monotone _ h),ht',ht'.trans
      (mul_le_mul_of_nonneg_left hcw (mul_nonneg (vol_pos _ _).le (by linarith)))⟩

def need (d r a : ℕ) (rand : Bool) (M L R β δ : ℝ) :=
  (signal d (r+1) a M L R β/8)^(2*(d+1)) /
    stretchCost (d+1) rand β δ ^ (2*(r+1) + exponent rand (d+1) a)

theorem need_pos (d r a : ℕ) (rand : Bool) (hm : 0 < M) (hl : 0 < L)
    (hr : 0 < R) (hb : 0 < β) (hd : δ < 1/2) :
    0 < need d r a rand M L R β δ := by
  have hm' : 0 < multiplier rand β δ := lt_of_lt_of_le zero_lt_one (mult_gt _ hb hd).1
  have hs := positive d (r+1) a hm hl hr hb
  have hv := vol_pos (d+1) 1
  unfold need stretchCost
  positivity

theorem constraint (u : E) (hu : ‖u‖ = 1) (ha : a ≤ 1)
    (hm : 0 < M) (hl : 0 < L) (hr : 0 < R) (hb : 0 < β)
    (hd : δ < 1/2) (hp : 1 ≤ price) (he : 0 < ε) (hw : 1 ≤ W)
    (ok : feasible rand r a price M L R β ε δ W d (2^G) E) :
    vol (d+1) G ≤ vol (d+1) (r+1) * stretchCost (d+1) rand β δ * W ∨
    need d r a rand M L R β δ ≤ gate (d+1) (r+1) (exponent rand (d+1) a) price ε W := by
  have hp' : 0 < price := by linarith
  have hw' : 0 < W := by linarith
  have hd' : 0 < d+1 := by omega
  have hx := (mult_gt rand hb hd).1
  obtain ⟨t,k,h₁,h₂,h₃,h₄⟩ := choose_lower hd' hx hp hw
  by_cases h : G ≤ (r+1)+(t+k)
  · left
    refine (vol_monotone _ h).trans ?_
    rw [vol_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left h₄ (vol_pos _ _).le
  right
  let m := 2^(G-((r+1)+(t+k)))
  have heq : 2^G = 2^t*(2^(r+1)*(2^k*m)) := by
    unfold m
    rw [← pow_add, ← pow_add, ← pow_add, show t+(r+1+(k+(G-((r+1)+(t+k)))))=G by omega]
  have hbound : (signal d (r+1) a M L R β/8)^(2*(d+1)) ≤
      capacity (d+1) (r+1) (exponent rand (d+1) a) ε (vol (d+1) t) (vol (d+1) (t+k)) := by
    have h₅ := scarce _ hb hd hp' hw' h₁ h₂
    have h₆ := le_of_not_gt fun htest ↦ h₅.not_ge (force u hu ha hm hl hr hb hd hp' he hw'.le
      ok heq ⟨_,rfl⟩ htest)
    have h₇ := (capacity_test rand hd' (by norm_num : (0:ℝ)<1) _ _ _ _ _ _).mp h₆
    simpa [confidence] using h₇
  let K := stretchCost (d+1) rand β δ
  have hK : 0 < K := mul_pos (vol_pos _ _) (lt_of_lt_of_le zero_lt_one hx)
  refine (div_le_iff₀ (pow_pos hK _)).mpr ?_
  refine (hbound.trans (capacity_mono _ _ _ _ (vol_pos _ _).le (vol_pos _ _).le
      h₃ h₄)).trans_eq ?_
  unfold gate capacity K stretchCost
  simp only [pow_add,mul_pow]
  ring

def lower (d r a : ℕ) (rand : Bool) (M L R β δ : ℝ) :=
  max (vol (d+1) (r+1) * stretchCost (d+1) rand β δ)
    (max 1 (1/need d r a rand M L R β δ))

theorem lower_bound (u : E) (hu : ‖u‖ = 1) (ha : a ≤ 1)
    (hm : 0 < M) (hl : 0 < L) (hr : 0 < R) (hb : 0 < β)
    (hd : δ < 1/2) (hp : 1 ≤ price) (he : 0 < ε) (he' : ε < 1)
    (heM : ε < M) (hec : ε < need d r a rand M L R β δ)
    (ok : feasible rand r a price M L R β ε δ W d (2^G) E) :
    expense (d+1) r a G rand price ε ≤ lower d r a rand M L R β δ * W := by
  let K := lower d r a rand M L R β δ
  have hw := one u hu hp hm hl hr hd heM ok
  have hw' : 0 < W := by linarith
  have hk : 1 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hp' : 0 < price := by linarith
  have hk' : 0 < K := by linarith
  have hneed := need_pos d r a rand hm hl hr hb hd
  apply (rate_le (d:=d+1) (s:=r+1) (by omega) (by omega)
    (mul_nonneg hk'.le hw'.le) hp' he he').mpr
  rcases constraint u hu ha hm hl hr hb hd hp he hw ok with h|h
  · exact Or.inl (h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw'.le))
  · right
    have hsmall := (pow_le_of_le_one he.le he'.le
      (by omega : 2*(d+1) ≠ 0)).trans_lt hec
    have hi : 1 / need d r a rand M L R β δ ≤ K :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hu' := (div_le_iff₀ hneed).mp hi
    exact (hu'.trans (mul_le_mul_of_nonneg_left h hk'.le)).trans
      (gate_grow (Nat.succ_pos r) hw' hp he hk (hsmall.trans_le h))

end CertifiedAttention.Price
