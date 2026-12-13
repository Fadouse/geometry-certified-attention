module

public import CertifiedAttention.PriceGrid

/-!
# Inverting the two-price error scale

All exponents in the feasibility test are natural. The variable b in
this module is twice the b in the paper. Raising the squared error to
power d allows the same test for deterministic and randomized queries.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Price
open Real Resolution

variable {s b d t j G a : ℕ} {x y n ε price k δ : ℝ}

def exponent (rand : Bool) (d a : ℕ) := 2*a + if rand then d else 0
def confidence (rand : Bool) (δ : ℝ) := if rand then δ else 1
def coarseSize (price x : ℝ) := max 1 (x/price)
def capacity (d s b : ℕ) (ε N P : ℝ) := ε^(2*d) * P^b * N^(2*s)
def gate (d s b : ℕ) (price ε x : ℝ) := capacity d s b ε (coarseSize price x) x

/-- Equivalent to the three terms of the paper. The denominator b is
doubled so the common power of the tolerance is 2d. -/
def rate (d s b : ℕ) (n price ε : ℝ) :=
  min n (min (if b=0 then n else (1/ε^(2*d))^((b:ℝ)⁻¹))
             ((price^(2*s)/ε^(2*d))^(((2*s+b:ℕ):ℝ)⁻¹)))

theorem root_le (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : b ≠ 0) :
    x^((b:ℝ)⁻¹) ≤ y ↔ x ≤ y^b := by
  constructor
  · intro h
    simpa only [rpow_inv_natCast_pow hx hb] using pow_le_pow_left₀ (Real.rpow_nonneg hx _) h b
  · intro h
    exact le_of_pow_le_pow_left₀ hb hy (by rw [rpow_inv_natCast_pow hx hb]; exact h)

theorem gate_max (d s b : ℕ) (hx : 0 ≤ x) (he : 0 < ε) (hp : 0 < price) :
    gate d s b price ε x =
      max (ε^(2*d)*x^b) (ε^(2*d)*x^b*(x/price)^(2*s)) := by
  unfold gate capacity coarseSize
  rcases le_total 1 (x/price) with h|h
  · rw [max_eq_right h,max_eq_right]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ h)
  · rw [max_eq_left h,one_pow,mul_one,max_eq_left]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) h)

theorem rate_le (hd : 0 < d) (hs : 0 < s) (hx : 0 ≤ x) (hp : 0 < price)
    (he : 0 < ε) (he' : ε < 1) :
    rate d s b n price ε ≤ x ↔ n ≤ x ∨ 1 ≤ gate d s b price ε x := by
  have hcombo :
      (price^(2*s)/ε^(2*d))^(((2*s+b:ℕ):ℝ)⁻¹) ≤ x ↔
      1 ≤ ε^(2*d)*x^b*(x/price)^(2*s) := by
    rw [root_le (by positivity) hx (by omega),div_le_iff₀ (by positivity),pow_add,div_pow,
      ← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
    ring_nf
  rw [rate,min_le_iff,min_le_iff,hcombo,gate_max _ _ _ hx he hp,le_max_iff]
  by_cases h : b=0
  · have h₁ := pow_lt_one₀ he.le he' (by omega : 2*d ≠ 0)
    rw [ite_eq_left h,h,pow_zero,mul_one]
    simp only [not_le.mpr h₁,false_or]
    tauto
  · rw [ite_eq_right h,root_le (by positivity) hx h,div_le_iff₀ (by positivity),
      mul_comm (x^b)]

theorem rate_one (d s b : ℕ) (hn : 1 ≤ n) (hp : 1 ≤ price)
    (he : 0 < ε) (he' : ε ≤ 1) : 1 ≤ rate d s b n price ε := by
  have h := pow_le_one₀ he.le he' (n:=2*d)
  refine le_min hn (le_min ?_ (one_le_rpow
    ((one_le_div (by positivity)).mpr (h.trans (one_le_pow₀ hp))) (by positivity)))
  split
  · exact hn
  · exact one_le_rpow ((one_le_div (by positivity)).mpr h) (by positivity)

theorem gate_grow (hs : 0 < s) (hx : 0 < x) (hp : 1 ≤ price) (he : 0 < ε)
    (hk : 1 ≤ k) (h : ε^(2*d) < gate d s b price ε x) :
    k * gate d s b price ε x ≤ gate d s b price ε (k*x) := by
  have hk' : 0 < k := by linarith
  have hp' : 0 < price := by linarith
  have hcv : 0 ≤ coarseSize price x := by unfold coarseSize; positivity
  have hmono : coarseSize price x ≤ coarseSize price (k*x) :=
    max_le_max le_rfl (div_le_div_of_nonneg_right (le_mul_of_one_le_left hx.le hk) hp'.le)
  by_cases hb : b=0
  · have ht : 1 ≤ x/price := by
      by_contra! h'
      rw [gate,capacity,coarseSize,max_eq_left h'.le,hb,pow_zero,one_pow,mul_one,mul_one] at h
      exact h.false
    have ht' := ht.trans (div_le_div_of_nonneg_right (le_mul_of_one_le_left hx.le hk) hp'.le)
    rw [gate,gate,capacity,capacity,coarseSize,coarseSize,max_eq_right ht,
      max_eq_right ht',hb,pow_zero,pow_zero,mul_one,mul_div_assoc,mul_pow]
    rw [mul_left_comm k]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_self_pow₀ hk (by omega)) (by positivity)) (by positivity)
  · rw [gate,gate,capacity,capacity,mul_pow k x]
    have hk'' := le_self_pow₀ hk hb
    calc
      _ = ε^(2*d)*(k*x^b)*coarseSize price x^(2*s) := by ring
      _ ≤ _ := by gcongr

theorem vol_pos (d t : ℕ) : 0 < vol d t := by unfold vol; positivity

theorem vol_one (d t : ℕ) : 1 ≤ vol d t := by
  unfold vol
  exact_mod_cast one_le_pow₀ (by norm_num : 1 ≤ (2:ℕ)) (n:=d*t)

theorem vol_add (d t j : ℕ) : vol d (t+j) = vol d t * vol d j := by
  simp only [vol,Nat.mul_add,pow_add,Nat.cast_mul]

theorem vol_power (d t : ℕ) : vol d t = ((2:ℝ)^t)^d := by
  simp [vol,← pow_mul,Nat.mul_comm d t]

theorem vol_monotone (d : ℕ) : Monotone (vol d) := by
  intro j k h
  unfold vol
  exact Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ h))

theorem levels (d : ℕ) (hd : 0 < d) (hx : 1 ≤ x) :
    ∃ t, x ≤ vol d t ∧ vol d t ≤ vol d 1*x ∧ (t=0 ∨ 1 < x) := by
  have he : ∃ t, x ≤ vol d t := by
    obtain ⟨t,ht⟩ := pow_unbounded_of_one_lt x (by norm_num : (1:ℝ)<2)
    refine ⟨t,ht.le.trans ?_⟩
    simp only [vol,Nat.cast_pow,Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left _ hd)
  classical
  let t := Nat.find he
  have hhi (i) (hi : x ≤ vol d i) : t ≤ i := Nat.find_min' he hi
  refine ⟨t,Nat.find_spec he,?_,or_iff_not_imp_left.mpr (fun hn ↦ ?_)⟩
  · rcases t with _|y
    · simpa [vol] using (one_le_mul_of_one_le_of_one_le (vol_one d 1) hx)
    · have hh : vol d y < x := lt_of_not_ge fun h ↦
        (not_le.mpr (Nat.lt_succ_self y)) (hhi _ h)
      rw [vol_add,mul_comm]
      exact mul_le_mul_of_nonneg_left hh.le (vol_pos _ _).le
  · have hh : vol d 0 < x := lt_of_not_ge fun h ↦ hn (Nat.eq_zero_of_le_zero (hhi _ h))
    simpa [vol] using hh

theorem scaled (d s a t j : ℕ) (x : ℝ) :
    ((x * scale t ^ s * scale j ^ a)^2)^d =
    x^(2*d)/(vol d t^(2*s) * vol d j^(2*a)) := by
  simp only [vol_power,scale,div_eq_mul_inv,mul_inv_rev,inv_pow,← pow_mul,mul_pow]
  ring_nf

theorem capacity_test (rand : Bool) (hd : 0 < d) (hδ : 0 < δ) (x ε : ℝ) (s a t j : ℕ) :
    (x * scale t^s * scale j^a)^2 ≤ ε^2 * (if rand then vol d j * δ else 1) ↔
      x^(2*d) ≤ capacity d s (exponent rand d a) ε (vol d t) (vol d j) *
        confidence rand δ ^ d := by
  have ht := vol_pos d t
  have hj := vol_pos d j
  have h : 0 ≤ ε^2 * (if rand then vol d j * δ else 1) := by split <;> positivity
  rw [← pow_le_pow_iff_left₀ (sq_nonneg _) h hd.ne',scaled,div_le_iff₀ (by positivity)]
  cases rand <;> simp only [exponent,capacity,confidence,ite_true,Bool.false_eq_true,
    ite_false,pow_add,one_pow,mul_one,mul_pow,← pow_mul] <;> ring_nf

theorem capacity_mono (d s b : ℕ) (ε : ℝ) {N N' P P' : ℝ}
    (hn : 0 ≤ N) (hp : 0 ≤ P) (hn' : N ≤ N') (hp' : P ≤ P') :
    capacity d s b ε N P ≤ capacity d s b ε N' P' := by
  have h : 0 ≤ ε^(2*d) := by rw [pow_mul];positivity
  have hP := hp.trans hp'
  unfold capacity
  gcongr

end CertifiedAttention.Price
