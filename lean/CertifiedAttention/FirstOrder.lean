module

public import CertifiedAttention.Crossover

/-!
# Theorem 12(b.v) · Eqs. (21), (23), (30)

Order-one closure on the balanced lattice, with the ball envelope. The lower bound is
on the price in Eq. (21), not on the error of every possible first-order estimator.
The scale `t` is `β √d a/g`. A box comprises equal-size leaves; `x` lists all its scores
centred at the box mean, indexed first by leaf and then by position within the leaf.
-/

@[expose] public section
noncomputable section
namespace CertifiedAttention.Grid
open Finset Real Node Frontier

/-- Theorem 12(b.v), Eq. (30). The score spread of a box dominates the common leaf spread. -/
theorem box_spread {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (x : I → J → ℝ) {σ : ℝ} (hv : ∀ i, σ ^ 2 ≤ avg (fun j ↦ (x i j - avg (x i)) ^ 2)) :
    σ ≤ rms (fun p : I × J ↦ x p.1 p.2) := by
  refine le_of_sq_le_sq ?_ (show 0 ≤ rms (fun p : I × J ↦ x p.1 p.2) from sqrt_nonneg _)
  rw [rms_sq, avg_product]
  apply le_avg
  intro i
  have h := hv i
  rw [variance] at h
  exact h.trans (sub_le_self _ (sq_nonneg _))

variable {a d m : ℕ} {β g σ M ε t u l : ℝ}

/-- Theorem 12(b.v), Eqs. (8), (30). The ball and Samuelson caps are both at least `t/2`.
Each side of the box has `n i ≥ a` grid points and its occupancy satisfies `m ≥ a^d`. -/
theorem box_cap (n : Fin d → ℕ) (ha : 2 ≤ a) (hn : ∀ i, a ≤ n i) (hm : a ^ d ≤ m)
    (hb : 0 ≤ β) (hg : 0 < g) (hs : β / 2 * (a / g) ≤ σ) :
    β * √(d : ℝ) * (a / g) / 2 ≤ min
      (β / g * √(∑ i, ((n i : ℝ) - 1) ^ 2)) (σ * √((m : ℝ) - 1)) := by
  have ha' : 2 ≤ (a : ℝ) := by exact_mod_cast ha
  have hd : d + 1 ≤ m := d.lt_two_pow_self.trans_le ((Nat.pow_le_pow_left ha d).trans hm)
  have hd' : (d : ℝ) ≤ m - 1 := by rw [le_sub_iff_add_le]; exact_mod_cast hd
  have hr : (d : ℝ) * ((a : ℝ) / 2) ^ 2 ≤ ∑ i, ((n i : ℝ) - 1) ^ 2 := by
    rw [show (d : ℝ) * ((a : ℝ) / 2) ^ 2 = ∑ _ : Fin d, ((a : ℝ) / 2) ^ 2 by simp]
    apply sum_le_sum
    intro i _
    have h : (a : ℝ) ≤ n i := by exact_mod_cast hn i
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  refine le_min ?_ ?_
  · have h := sqrt_le_sqrt hr
    rw [sqrt_mul (by positivity), sqrt_sq (by positivity)] at h
    exact le_trans (by ring_nf; exact le_rfl) (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ β / g))
  · have hσ : 0 ≤ σ := (by positivity : 0 ≤ β / 2 * (a / g)).trans hs
    exact le_trans (by ring_nf; exact le_rfl) (mul_le_mul hs (sqrt_le_sqrt hd') (sqrt_nonneg _) hσ)

/-- Theorem 12(b.v), Eq. (21). The lower bracket cannot cancel the cost of a large cap:
`exp l ≤ 1 + ξ(u)` for centred scores in `[-u,u]`. -/
theorem first_mass {J : Type*} [Fintype J] [Nonempty J] (x : J → ℝ) (hc : avg x = 0)
    (hx : ∀ i, |x i| ≤ u) (hl : l ≤ kappa x) : exp l ≤ 1 + xi u := by
  have h (i : J) : boltz x i ≤ 1 + x i + xi u := by
    have hb : x i ^ 2 ≤ u ^ 2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
    have hp := Bennett.phi_mono ((le_abs_self _).trans (hx i))
    unfold boltz xi
    linarith [Bennett.exp_remainder (x i), Bennett.exp_remainder u,
      mul_le_mul hb hp (Bennett.phi_nonneg _) (sq_nonneg _)]
  have he := exp_le_exp.mpr hl
  rw [exp_kappa] at he
  simpa only [avg_add, avg_const, hc, add_zero] using he.trans (avg_mono h)

/-- Theorem 12(b.v), Eq. (21). The nonlinear term alone charges `M t²/(16+2t²)` on
an unopened box, irrespective of its mixed response. -/
theorem first_floor {k v : ℝ} (hm : 0 ≤ M) (ht : 0 ≤ t) (hu : t / 2 ≤ u)
    (hl : exp l ≤ 1 + xi u) (hk : l ≤ k) (hv : 0 ≤ v) :
    M * (t ^ 2 / (16 + 2 * t ^ 2)) ≤
      (exp (-l) - exp (-k)) / 2 * v + M * exp (-l) * max (xi (-u)) (xi u) / 2 := by
  have hu' : 0 ≤ u := by linarith
  have hx : u ^ 2 / 2 ≤ xi u := by
    unfold xi
    linarith [Small.cosh_lower u, self_le_sinh_iff.mpr hu', cosh_add_sinh u]
  have hr : t ^ 2 / (16 + 2 * t ^ 2) ≤ exp (-l) * xi u / 2 := by
    rw [exp_neg, inv_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hl (sq_nonneg t), pow_le_pow_left₀ (by positivity) hu 2]
  have hgap := sub_nonneg.mpr (exp_le_exp.mpr (neg_le_neg hk))
  refine le_add_of_nonneg_of_le (by positivity) ?_
  refine (mul_le_mul_of_nonneg_left hr hm).trans ?_
  rw [← mul_div_assoc, ← mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
    (by norm_num)

/-- Theorem 12(b.v), Eq. (21). At `t ≥ 8 √(ε/M)` this price is at least twice the budget. -/
theorem first_price (he : 0 < ε) (hm : 0 < M) (he' : ε ≤ M / 8) (ht : 8 * √(ε / M) ≤ t) :
    2 * ε ≤ min (M * (t ^ 2 / (16 + 2 * t ^ 2))) M := by
  have h := pow_le_pow_left₀ (by positivity) ht 2
  rw [mul_pow, sq_sqrt (by positivity), ← mul_div_assoc, div_le_iff₀ hm] at h
  refine le_min ?_ (by linarith)
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right he' (sq_nonneg t)]

/-- Theorem 12(b.v), Eqs. (21)–(23). Summing the order-one prices on any certified
frontier leaves at most half the true mass unread. -/
theorem first_necessity {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    (k : ι → Mode) (l z u e : ι → ℝ) (v : ι → E) (A : E) (cold : Finset ι)
    (he : 0 < ε) (hm : 0 < M) (he' : ε ≤ M / 8) (ht : 8 * √(ε / M) ≤ t)
    (hl : ∀ i, 0 < l i) (hlz : ∀ i, l i ≤ z i) (hzu : ∀ i, z i ≤ u i)
    (hk : ∀ i, i ∈ cold ↔ k i ≠ .exactNode)
    (hf : ∀ i ∈ cold, M * (t ^ 2 / (16 + 2 * t ^ 2)) ≤ e i)
    (hcost : totalCost k l u e M v A ≤ ε) : ∑ i ∈ cold, z i / (∑ j, z j) ≤ 1 / 2 := by
  have hpos : 0 < t := (by positivity : 0 < 8 * √(ε / M)).trans_le ht
  have hc : 0 < t ^ 2 / (16 + 2 * t ^ 2) := by positivity
  exact half_mass he (first_price he hm he' ht)
    (necessity k l z u e v A cold hm hc hm hl hlz hzu hk hf hcost)

/-- Theorem 12(b.v), Eq. (23). At `t ≤ √(ε/M)/2` the all-leaf frontier closes
without opening a leaf. -/
theorem first_resolved (he : 0 < ε) (hm : 0 < M) (he' : ε ≤ M / 8) (ht : 0 ≤ t)
    (hx : t ≤ √(ε / M) / 2) :
    t ≤ 1 ∧ 1 / 4 * (2 * M) * t ^ 3 + 6 / 5 * M * t ^ 2 ≤ ε := by
  have h := pow_le_pow_left₀ ht hx 2
  rw [div_pow, sq_sqrt (by positivity), div_div, le_div_iff₀ (by positivity)] at h
  have h1 : t ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    apply le_of_mul_le_mul_left _ hm
    linarith
  refine ⟨h1, ?_⟩
  have hpow := pow_le_pow_of_le_one ht h1 (by decide : 2 ≤ 3)
  linarith [mul_le_mul_of_nonneg_left hpow hm.le]

end CertifiedAttention.Grid
