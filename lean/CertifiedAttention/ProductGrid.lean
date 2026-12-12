module

public import CertifiedAttention.SinhRatio
public import CertifiedAttention.Crossover

/-!
# Product-lattice corollary to Theorem 12 · Eqs. (21a), (31a)

At a common depth `d * t` the centred score distribution is the same in each cube.
The exact shares are the softmax of the centre scores `c`. The estimator takes only
these scores, the query, the grid geometry, the stored means and mixed-moment columns.
We compare it with the dense Gibbs mean over the entire product of cubes and rows.
-/

@[expose] public section
noncomputable section
namespace CertifiedAttention
open Finset Real Node Values

namespace Frontier
variable {I : Type*} [Fintype I] [Nonempty I]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Product-lattice corollary to Theorem 12, Eq. (22). A closed node with exact mass
has the true minimax weight and zero mass discrepancy, even when its mean is unknown. -/
theorem exact_mass {z a : ℝ} (hz : 0 < z) (ha : 0 ≤ a) :
    minimax z z a = z ∧ delta z z a = 0 := by
  obtain ⟨h₁, h₂, _⟩ := minimax_safety hz le_rfl ha
  exact ⟨le_antisymm h₂ h₁, by simp [delta]⟩

/-- Product-lattice corollary to Theorem 12, Eq. (3). With exact shares, a common local
error bounds the error of the entire frontier. -/
theorem exact_share_bound (c : I → ℝ) (v w : I → E) {B : ℝ} (h : ∀ i, ‖v i - w i‖ ≤ B) :
    ‖mean c univ v - mean c univ w‖ ≤ B := by
  rw [mean, mean, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, prob c univ i * B := by
      apply sum_le_sum
      intro i _
      have hp := (prob_pos c _ univ_nonempty i).le
      rw [← smul_sub, norm_smul_of_nonneg hp]
      exact mul_le_mul_of_nonneg_left (h i) hp
    _ = _ := by rw [← sum_mul, sum_prob c _ univ_nonempty, one_mul]

end Frontier

namespace Grid
variable {I J : Type*} [Fintype I] [Fintype J]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m d t : ℕ}

/-- Product-lattice corollary to Theorem 12, Eq. (31a). Recover the mass of a whole cube
from its centre score, side count and one log ratio per axis. -/
theorem cube_mass (m : ℕ) [NeZero m] (q : Fin d → ℝ) (c : ℝ) :
    mass (fun i ↦ c + score (a := m) q i) univ =
      (m : ℝ) ^ d * exp (c + ∑ j, logRatio m (q j)) := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  rw [← product_cgf, exp_add, exp_kappa, avg, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Nat.cast_pow]
  simp only [mass, boltz, exp_add, ← mul_sum]
  field_simp

/-- Product-lattice corollary to Theorem 12, Eq. (3). The partition mass factors into
a sum over cube centres and the common centred mass. -/
theorem translated_mass (c : I → ℝ) (x : J → ℝ) :
    mass (fun p : I × J ↦ c p.1 + x p.2) univ = mass c univ * mass x univ := by
  simp only [mass, Fintype.sum_prod_type, exp_add, ← mul_sum, ← sum_mul]

/-- Product-lattice corollary to Theorem 12, Eq. (3). The common factor cancels from
the true share of every cube. -/
theorem translated_share [Nonempty J] (c : I → ℝ) (x : J → ℝ) (i : I) :
    mass (fun j ↦ c i + x j) univ / mass (fun p : I × J ↦ c p.1 + x p.2) univ =
      prob c univ i := by
  have h : mass (fun j ↦ c i + x j) univ = exp (c i) * mass x univ := by
    simp only [mass, exp_add, ← mul_sum]
  rw [h, translated_mass, mul_div_mul_right _ _ (mass_pos x _ univ_nonempty).ne', prob]

/-- Product-lattice corollary to Theorem 12, Eq. (3). Mix the within-cube means by the
centre softmax to recover the dense output, not just its mass. -/
theorem translated_mean (c : I → ℝ) (x : J → ℝ) (v : I → J → E) :
    mean (fun p : I × J ↦ c p.1 + x p.2) univ (fun p ↦ v p.1 p.2) =
      mean c univ (fun i ↦ mean x univ (v i)) := by
  simp only [mean, Fintype.sum_prod_type, prob, translated_mass, exp_add, smul_sum,
    ← mul_smul, div_mul_div_comm]

/-- Column `j` of the centred cross moment `Σ_VK` in intrinsic lattice coordinates. -/
def mixedColumn (δ : ℝ) (V : Weights (Fin d → Fin m) →L[ℝ] E) (j : Fin d) :=
  response V (fun i ↦ δ * coord (i j))

/-- Product-lattice corollary to Theorem 12, Eq. (21a). The mixed response is a matrix–vector
product of stored columns with the query. -/
theorem mixed_action (δ : ℝ) (V : Weights (Fin d → Fin m) →L[ℝ] E) (q : Fin d → ℝ) :
    response V (score (fun j ↦ δ * q j)) = ∑ j, q j • mixedColumn δ V j := by
  simp only [mixedColumn, response_sum, score, sum_smul, smul_sum, smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ ?_
  congr 1
  ring

/-- Row-free estimator on one level. Its arguments are geometry, the query, centre scores,
value means `b` and mixed-moment columns `T`. -/
def cubeEstimate (m : ℕ) (δ : ℝ) (q : Fin d → ℝ) (c : I → ℝ) (b : I → E) (T : I → Fin d → E) :=
  mean c univ (fun i ↦ exp (-(∑ j, logRatio m (δ * q j))) • (b i + ∑ j, q j • T i j))

/-- Product-lattice corollary to Theorem 12. On the balanced lattice of (b.iv), the
stored mean is zero, so the order-one estimate has only the mixed term. -/
theorem balanced_estimate [NeZero m] (δ : ℝ) (q : Fin d → ℝ) (c : I → ℝ)
    (V : I → Weights (Fin d → Fin m) →L[ℝ] E) (hc : ∀ i, ∑ j, row (V i) j = 0) :
    cubeEstimate m δ q c (fun i ↦ response (V i) (fun _ ↦ 1)) (fun i ↦ mixedColumn δ (V i)) =
      mean c univ (fun i ↦ exp (-kappa (score (a := m) (fun j ↦ δ * q j))) •
        response (V i) (score (fun j ↦ δ * q j))) := by
  simp only [cubeEstimate, constant_response, hc, smul_zero, zero_add, product_cgf, mixed_action]

/-- Dense Gibbs output on the same cubes. -/
def cubeTruth (δ : ℝ) (q : Fin d → ℝ) (c : I → ℝ)
    (V : I → Weights (Fin d → Fin m) →L[ℝ] E) :=
  mean (fun p : I × (Fin d → Fin m) ↦ c p.1 + score (fun j ↦ δ * q j) p.2) univ
    (fun p ↦ row (V p.1) p.2)

/-- Product-lattice corollary to Theorem 12, Eqs. (21a), (31a). Exact shares and the
positive Taylor remainder give a single common price for arbitrary bounded values. -/
theorem product_error [Nonempty I] [NeZero m] (δ : ℝ) (q : Fin d → ℝ) (c : I → ℝ)
    (V : I → Weights (Fin d → Fin m) →L[ℝ] E) {M : ℝ} (hv : ∀ i j, ‖row (V i) j‖ ≤ M) :
    ‖cubeEstimate m δ q c (fun i ↦ response (V i) (fun _ ↦ 1)) (fun i ↦ mixedColumn δ (V i)) -
      cubeTruth δ q c V‖ ≤ M * (1 - exp (-kappa (score (a := m) (fun j ↦ δ * q j)))) := by
  rw [cubeEstimate, cubeTruth, translated_mean c _ (fun i j ↦ row (V i) j)]
  apply Frontier.exact_share_bound
  intro i
  rw [← mixed_action, ← product_cgf, norm_sub_rev]
  exact raw_radius_exact (V i) _ (centered _ _) (hv i)

/-- Product-lattice corollary to Theorem 12, Eqs. (30), (31a). The side has `m = g / 2^t`
points. This is the exact finite-grid variance, including the endpoint correction. -/
theorem cube_half_variance [NeZero m] (q : Fin d → ℝ) {R g β : ℝ} (hg : g = m * (2 : ℝ) ^ t)
    (hb : β ^ 2 = R ^ 2 * ∑ j, q j ^ 2) :
    rms (score (a := m) (fun j ↦ R / g * q j)) ^ 2 / 2 =
      (1 - 1 / (m : ℝ) ^ 2) * (β / 2 ^ t) ^ 2 / 6 := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hg' : 0 < g := by rw [hg]; positivity
  rw [leaf_variance m q hg' hb, hg]
  field_simp
  ring

/-- Product-lattice corollary to Theorem 12, Eq. (31a). The finite-grid correction makes
the relaxed proxy strictly larger at nonzero scale. -/
theorem finite_grid_gain (m : ℕ) [NeZero m] {u : ℝ} (hu : 0 < u) :
    (1 - 1 / (m : ℝ) ^ 2) * u ^ 2 / 6 < u ^ 2 / 6 := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hp : 0 < (1 / (m : ℝ) ^ 2) * u ^ 2 := by positivity
  linarith

/-- Product-lattice corollary to Theorem 12, Eq. (31a). Convert the common local price to
the dimension-free bound `M (β / 2^t)² / 6`, also valid at `β = 0`. -/
theorem product_price [NeZero m] (q : Fin d → ℝ) {R g β M : ℝ} (hg : g = m * (2 : ℝ) ^ t)
    (hb : β ^ 2 = R ^ 2 * ∑ j, q j ^ 2) (hm : 0 ≤ M) :
    M * (1 - exp (-kappa (score (a := m) (fun j ↦ R / g * q j)))) ≤ M * (β / 2 ^ t) ^ 2 / 6 := by
  let x := score (a := m) (fun j ↦ R / g * q j)
  have h : 1 - exp (-kappa x) ≤ kappa x := by linarith [add_one_le_exp (-kappa x)]
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hm
  refine (h.trans (product_subgaussian m _)).trans ?_
  rw [cube_half_variance q hg hb]
  linarith [mul_nonneg (by positivity : 0 ≤ 1 / (m : ℝ) ^ 2) (sq_nonneg (β / 2 ^ t))]

/-- The base of the product-grid resolution threshold. -/
def productBase (β M ε : ℝ) := β * √(M / (6 * ε))

/-- Product-lattice corollary to Theorem 12, Eq. (31a). The least dyadic scale is available
under `n ≥ b productBase^d`, fits the tolerance, and bounds the frontier independently of `n`.
Here `L` counts full cycles of `d` bisections. -/
theorem product_resolution {a g L : ℕ} (hd : d ≠ 0) (ha : 0 < a) (hg : g = a * 2 ^ L)
    {β M ε : ℝ} (hb : 0 ≤ β) (hm : 0 ≤ M) (he : 0 < ε)
    (hn : (a : ℝ) ^ d * productBase β M ε ^ d ≤ (g : ℝ) ^ d) :
    ∃ t ≤ L, IsLeast {s : ℕ | productBase β M ε ≤ (2 : ℝ) ^ s} t ∧
      (2 : ℝ) ^ (d * t) < (2 * max 1 (productBase β M ε)) ^ d ∧
      M * (β / 2 ^ t) ^ 2 / 6 ≤ ε := by
  let x := productBase β M ε
  have hx : 0 ≤ x := by unfold x productBase; positivity
  have hlo : x ≤ (2 : ℝ) ^ L := by
    have hg' : (g : ℝ) = a * (2 : ℝ) ^ L := by exact_mod_cast hg
    rw [hg', ← mul_pow] at hn
    exact le_of_mul_le_mul_left ((pow_le_pow_iff_left₀
      (mul_nonneg (Nat.cast_nonneg _) hx) (by positivity) hd).mp hn) (by positivity : 0 < (a : ℝ))
  obtain ⟨t, ht, hmin, hmax⟩ := dyadic hlo
  refine ⟨t, ht, ⟨hmin, ?_⟩, ?_, ?_⟩
  · intro j hj
    change x ≤ (2 : ℝ) ^ j at hj
    by_contra! hlt
    have hp : (2 : ℝ) ^ (j + 1) ≤ 2 ^ t := pow_le_pow_right₀ (by norm_num) hlt
    have hh : max 1 x ≤ (2 : ℝ) ^ j := max_le (one_le_pow₀ (by norm_num)) hj
    rw [pow_succ] at hp
    linarith
  · rw [mul_comm d t, pow_mul]
    exact (pow_lt_pow_iff_left₀ (by positivity) (by positivity) hd).mpr hmax
  · have hs := pow_le_pow_left₀ hx hmin 2
    unfold x productBase at hs
    rw [mul_pow, sq_sqrt (by positivity), ← mul_div_assoc, div_le_iff₀ (by positivity)] at hs
    field_simp
    linarith

/-- Product-lattice corollary to Theorem 12. End-to-end mathematical certificate for the
chosen level of `2^(dt)` cubes. The estimator sees only centre scores, means and mixed summaries;
the comparison is to all `g^d` rows, indexed as a cube and an offset within it. -/
theorem product_zero_read {a g L : ℕ} (hd : d ≠ 0) (ha : 0 < a) (hg : g = a * 2 ^ L)
    (q : Fin d → ℝ) {β R M ε : ℝ} (hβ : 0 ≤ β) (hb : β ^ 2 = R ^ 2 * ∑ j, q j ^ 2)
    (hm : 0 ≤ M) (he : 0 < ε) (hn : (a : ℝ) ^ d * productBase β M ε ^ d ≤ (g : ℝ) ^ d) :
    ∃ t ≤ L, ∃ m : ℕ, a ≤ m ∧ g = m * 2 ^ t ∧
      IsLeast {s : ℕ | productBase β M ε ≤ (2 : ℝ) ^ s} t ∧
      (2 : ℝ) ^ (d * t) < (2 * max 1 (productBase β M ε)) ^ d ∧
      ∀ (c : Fin (2 ^ (d * t)) → ℝ) (V : Fin (2 ^ (d * t)) → Weights (Fin d → Fin m) →L[ℝ] E),
        (∀ i j, ‖row (V i) j‖ ≤ M) →
        ‖cubeEstimate m (R / g) q c (fun i ↦ response (V i) (fun _ ↦ 1))
          (fun i ↦ mixedColumn (R / g) (V i)) - cubeTruth (R / g) q c V‖ ≤ ε := by
  obtain ⟨t, ht, hmin, hcount, hbudget⟩ := product_resolution hd ha hg hβ hm he hn
  let m := a * 2 ^ (L - t)
  have ha' : a ≤ m := Nat.le_mul_of_pos_right a (by positivity)
  have hm' : NeZero m := ⟨(ha.trans_le ha').ne'⟩
  have hg' : g = m * 2 ^ t := by
    unfold m
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel ht, hg]
  refine ⟨t, ht, m, ha', hg', hmin, hcount, ?_⟩
  intro c V hv
  have hs : (g : ℝ) = m * (2 : ℝ) ^ t := by exact_mod_cast hg'
  exact (product_error (R / g) q c V hv).trans ((product_price q hs hb hm).trans hbudget)

/-- Product-lattice corollary to Theorem 12. At `β a/g = √(6α)` the product test closes,
while in dimension at least eleven the ball test is already in the half-mass regime. -/
theorem product_ball_overlap (hd : 11 ≤ d) {α : ℝ} (ha : 0 ≤ α) :
    8 * √α ≤ √(d : ℝ) * √(6 * α) := by
  have hd' : 11 ≤ (d : ℝ) := by exact_mod_cast hd
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, mul_pow, sq_sqrt ha,
    sq_sqrt (Nat.cast_nonneg d), sq_sqrt (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hd' ha]

end Grid
end CertifiedAttention
