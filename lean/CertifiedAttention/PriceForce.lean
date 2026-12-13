module

public import CertifiedAttention.PriceWitness

/-!
# Two-price lower bound before optimizing depth

A budget W buys W single signs or W/price coarse cubes, or a mixture.
Their mass is too small when both dyadic levels exceed the corresponding
numbers by a suitable constant factor.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Price
open Real Finset Program Adaptive Oracle RegularGrid Resolution Strips
open CertifiedAttention.Lattice CertifiedAttention.Random

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d r t j k G a g m : ℕ} {M L R β ε δ price W : ℝ} {rand : Bool}

def repsCost (rand : Bool) (δ : ℝ) := if rand then (repetitions δ:ℝ) else 1

theorem groups (d t k : ℕ) :
    (Fintype.card (Boxes.Group d (2^t) (2^k)):ℝ) = vol (d+1) (t+k) := by
  rw [vol_add]
  simp [Boxes.Group,Rows,vol_power]

theorem force (u : E) (hu : ‖u‖ = 1) (ha : a ≤ 1)
    (hm : 0 < M) (hl : 0 < L) (hr : 0 < R) (hb : 0 < β)
    (hd : δ < 1/2) (hp : 0 < price) (he : 0 < ε) (hw : 0 ≤ W)
    (ok : feasible rand r a price M L R β ε δ W d g E)
    (hsplit : g = 2^t * (2^(r+1) * (2^k*m))) (hrest : ∃ i : ℕ, m = 2^i)
    (ht : ε^2*(if rand then vol (d+1) (t+k)*1 else 1) <
      (signal d (r+1) a M L R β / 8 * scale t^(r+1)*scale (t+k)^a)^2) :
    Peak.ψ β * vol (d+1) (t+k) / 2 ≤
      repsCost rand δ * (max 1 (vol (d+1) k/price) * W) := by
  subst g
  have h₀ : NeZero m := ⟨by obtain ⟨_,rfl⟩ := hrest; positivity⟩
  obtain ⟨A,f,H,hS,hH,hv⟩ := witness d (r+1) t k m ha hm hl hr hb u hu
  let S := signal d (r+1) a M L R β * scale t^(r+1) * scale (t+k)^a
  have hpos : 0 < S := mul_pos (mul_pos (positive _ _ _ hm hl hr hb)
    (pow_pos (scale_pos _) _)) (pow_pos (scale_pos _) _)
  change S ≤ H at hH
  rw [show signal d (r+1) a M L R β / 8 * scale t^(r+1)*scale (t+k)^a = S/8 by
    unfold S;ring] at ht
  let nod := fun i : RegularGrid.Node (d+1) (2^t*(2^(r+1)*(2^k*m))) ↦ i.val
  have hnest : ∀ q, Nested (enum d (r+1) (2^t) (2^k*m)) (nod q) := by
    obtain ⟨i,hi⟩ := hrest
    exact fun q ↦ tree ⟨k+i,by rw [hi,pow_add]⟩ (box_cyclic q)
  let v := fun w ↦ embed u (assign (Boxes.grid d (r+1) (2^t) (2^k) m)
    (Hidden.pattern A f) w)
  have htgt (w) : Game.targetValue R (Game.axis d R β) (v w) =
      Boxes.target β A f u w := by
    unfold v
    rw [Game.axis_target hr]
    unfold Boxes.target embed
    rw [Oracle.expand]
  have hden : Boxes.density d (2^k) price = max 1 (vol (d+1) k/price) := by
    simp [Boxes.density,Rows,vol_power]
  rw [← groups d t k,← hden]
  cases rand with
  | false =>
    obtain ⟨D,hok⟩ := ok
    have hsig : 2*ε ≤ H := by
      simp only [Bool.false_eq_true,ite_false,mul_one] at ht
      nlinarith
    have hc := Boxes.lower nod u hu hnest (Nat.lt_succ_self r) hp hb he hS D hsig
      (fun w ↦ by rw [← htgt];exact (hok (v w) (hv w)).2)
    rw [repsCost,ite_eq_right (by decide : false ≠ true),one_mul]
    exact hc.trans (mul_le_mul_of_nonneg_left (hok _ (hv _)).1 (by unfold Boxes.density; positivity))
  | true =>
    obtain ⟨Ω,ms,μ,hμ,D,hok⟩ := ok
    have hsig : 16*(Fintype.card (Boxes.Group d (2^t) (2^k)):ℝ)*(2*ε)^2 ≤ H^2 := by
      rw [groups]
      simp only [ite_true,mul_one] at ht
      nlinarith [pow_le_pow_left₀ hpos.le hH 2]
    exact Boxes.random_lower nod u hu hnest (Nat.lt_succ_self r) hp hb he hS μ D hd hw hsig
      (fun w ↦ by rw [← htgt]; exact hok _ (hv w))

def multiplier (rand : Bool) (β δ : ℝ) := 1 + 4*repsCost rand δ / Peak.ψ β

theorem mult_gt (rand : Bool) (hb : 0 < β) (hd : δ < 1/2) :
    1 ≤ multiplier rand β δ ∧ 2*repsCost rand δ < Peak.ψ β * multiplier rand β δ := by
  have hp := Peak.pos hb
  have hk : 0 < repsCost rand δ := by
    unfold repsCost
    split
    · exact (reps hd).1
    · norm_num
  unfold multiplier
  rw [mul_add,mul_one,mul_div_cancel₀ _ hp.ne']
  exact ⟨le_add_of_nonneg_right (by positivity),by linarith⟩

theorem scarce (d : ℕ) (hb : 0 < β) (hd : δ < 1/2) (hp : 0 < price) (hw : 0 < W)
    (ht : multiplier rand β δ * coarseSize price W ≤ vol d t)
    (hu : multiplier rand β δ * W ≤ vol d (t+k)) :
    repsCost rand δ * (max 1 (vol d k/price) * W) <
      Peak.ψ β * vol d (t+k) / 2 := by
  have hψ := Peak.pos hb
  have hmul := (mult_gt rand hb hd).2
  have hp₁ := vol_pos d k
  have hp₂ := vol_pos d t
  have hk := (mult_gt rand hb hd).1
  rcases le_total (vol d k/price) 1 with h|h
  · rw [max_eq_left h,one_mul]
    linarith only [mul_lt_mul_of_pos_right hmul hw,mul_le_mul_of_nonneg_left hu hψ.le]
  · rw [max_eq_right h,vol_add]
    have htop : multiplier rand β δ * (W/price) ≤ vol d t :=
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (zero_le_one.trans hk)).trans ht
    have h₁ : 2*repsCost rand δ * (W/price) < Peak.ψ β * vol d t := by
      nlinarith only [mul_lt_mul_of_pos_right hmul (div_pos hw hp),
        mul_le_mul_of_nonneg_left htop hψ.le]
    rw [show vol d k/price*W = W/price*vol d k by ring]
    linarith only [mul_lt_mul_of_pos_right h₁ hp₁]

end CertifiedAttention.Price
