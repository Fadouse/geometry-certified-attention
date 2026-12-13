module

public import CertifiedAttention.Attention
public import CertifiedAttention.Taylor

/-!
# Algorithm 1 on a fixed level

The certified error is computed from scalar polynomial moments, vector moments
and the diameter bound. The number of rows in a cell is arbitrary and positive.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Level
open Finset Real Node Block Attention Taylor

variable {K E : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Applying a query to a centred key gives the centred logit. -/
theorem query_dev {T : Type*} [Fintype T] (q : K →L[ℝ] ℝ) (k : T → K) (j : T) :
    dev (fun i ↦ q (k i)) j = q (k j - mean k) := by
  rw [dev, mean, map_sub, map_smul, map_sum, smul_eq_mul, avg, div_eq_inv_mul]

/-- The vector used by the first-order certificate is the cross-covariance action. -/
theorem mixed {T : Type*} [Fintype T] (q : K →L[ℝ] ℝ) (k : T → K) (v : T → E) :
    response id (fun i ↦ q (k i)) v =
      mean (fun j ↦ q (k j - mean k) • (v j - mean v)) := by
  simp only [response, weighted, id_eq, query_dev]

theorem score_radius {T : Type*} [Fintype T] [Nonempty T]
    (q : K →L[ℝ] ℝ) (k : T → K) {h : ℝ} (hk : ∀ j l, ‖k j - k l‖ ≤ h) (j : T) :
    |dev (fun i ↦ q (k i)) j| ≤ ‖q‖ * h := by
  rw [query_dev, ← Real.norm_eq_abs]
  exact (q.le_opNorm _).trans (mul_le_mul_of_nonneg_left (mean_diameter k hk j) (norm_nonneg _))

variable {I : Type*} {J : I → Type*} [Fintype I] [Nonempty I]
    [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)]
    (s : ∀ i, J i → ℝ) (v : ∀ i, J i → E)

def prediction (r : ℕ) (θ : ℝ) :=
  estimate s v (poly r) (fun i ↦ upper r θ (s i))

def price (r : ℕ) (M R θ : ℝ) :=
  certificate s M (fun i ↦ lower r θ (s i)) (fun i ↦ upper r θ (s i))
    (fun _ ↦ R) (fun _ ↦ rem r θ)

def budget (r : ℕ) (M R θ : ℝ) := 4*M*rem (r+1) θ + R*rem r θ

theorem certified (r : ℕ) {M R θ : ℝ}
    (hv : ∀ i j, ‖v i j‖ ≤ M)
    (hr : ∀ i j, ‖v i j - mean (v i)‖ ≤ R)
    (hs : ∀ i j, |dev (s i) j| ≤ θ) :
    ‖dense s v - prediction s v r θ‖ ≤ price s r M R θ ∧
      price s r M R θ ≤ budget r M R θ := by
  have hb := fun i ↦ bracket (s i) r (hs i)
  refine ⟨centred_bound s v (poly r) hv (fun i ↦ (hb i).2.1)
    (fun i ↦ (hb i).2.2.1) hr (fun i ↦ average_error (s i) r (hs i)), ?_⟩
  let i := Classical.arbitrary I
  let j := Classical.arbitrary (J i)
  have hM := (norm_nonneg _).trans (hv i j)
  have hR := (norm_nonneg _).trans (hr i j)
  have hθ := (abs_nonneg _).trans (hs i j)
  have hB : 0 ≤ budget r M R θ :=
    add_nonneg (mul_nonneg (by positivity) (rem_nonneg _ hθ))
      (mul_nonneg hR (rem_nonneg _ hθ))
  have hU : 0 < total s (fun i ↦ upper r θ (s i)) :=
    (mass_pos s).trans_le (mass_le s (fun i ↦ (hb i).2.2.1))
  rw [price, certificate, div_le_iff₀ hU, total, mul_sum]
  refine sum_le_sum fun c _ ↦ ?_
  calc
    _ ≤ offset (s c) * (2*M*(2*rem (r+1) θ) + R*rem r θ) :=
      mul_le_mul_of_nonneg_left
        (add_le_add_left (mul_le_mul_of_nonneg_left (hb c).2.2.2 (by positivity)) _)
        (offset_pos _).le
    _ = budget r M R θ * offset (s c) := by unfold budget; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (offset_pos _).le ((z_ge_one _).trans (hb c).2.2.1)) hB

theorem bounded (q : K →L[ℝ] ℝ) (k : ∀ i, J i → K) (r : ℕ) {M h : ℝ}
    (hv : ∀ i j, ‖v i j‖ ≤ M) (hk : ∀ i j l, ‖k i j - k i l‖ ≤ h) :
    let scores := fun i j ↦ q (k i j)
    let θ := ‖q‖ * h
    ‖dense scores v - prediction scores v r θ‖ ≤ price scores r M (2*M) θ ∧
      price scores r M (2*M) θ ≤ budget r M (2*M) θ := by
  refine certified _ _ _ hv (fun i j ↦ ?_) (fun i ↦ score_radius q _ (hk i))
  exact (norm_sub_le _ _).trans ((add_le_add (hv i j) (mean_le _ (hv i))).trans_eq (by ring))

theorem lipschitz (q : K →L[ℝ] ℝ) (k : ∀ i, J i → K) (r : ℕ) {M L h : ℝ}
    (hv : ∀ i j, ‖v i j‖ ≤ M) (hk : ∀ i j l, ‖k i j - k i l‖ ≤ h)
    (hL : 0 ≤ L) (hlip : ∀ i j l, ‖v i j - v i l‖ ≤ L * ‖k i j - k i l‖) :
    let scores := fun i j ↦ q (k i j)
    let θ := ‖q‖ * h
    let R := min (2*M) (L*h)
    ‖dense scores v - prediction scores v r θ‖ ≤ price scores r M R θ ∧
      price scores r M R θ ≤ budget r M R θ := by
  refine certified _ _ _ hv (fun i j ↦ le_min ?_ ?_) (fun i ↦ score_radius q _ (hk i))
  · exact (norm_sub_le _ _).trans ((add_le_add (hv i j) (mean_le _ (hv i))).trans_eq (by ring))
  · exact mean_diameter (v i)
      (fun j l ↦ (hlip i j l).trans (mul_le_mul_of_nonneg_left (hk i j l) hL)) j

end CertifiedAttention.Level
