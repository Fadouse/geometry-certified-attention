module

public import CertifiedAttention.Block

/-!
# Certified attention on a finite partition (Theorem 3)

Indexing rows by a dependent pair permits unequal cell sizes and any finite
partition. Scores and values are arbitrary. All means, residuals and masses
are calculated from those rows.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Attention
open Finset Real Node Block

variable {I E : Type*} {J : I → Type*}
    [Fintype I] [Nonempty I] [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ∀ i, J i → ℝ) (v : ∀ i, J i → E)

def mass := ∑ i, ∑ j, exp (s i j)
def numerator := ∑ i, ∑ j, exp (s i j) • v i j
def dense : E := (mass s)⁻¹ • numerator s v
def base := ∑ i, offset (s i)
def total (u : I → ℝ) := ∑ i, offset (s i) * u i

def first (u : I → ℝ) : E := (total s u)⁻¹ •
  ∑ i, offset (s i) • (mean (v i) + response id (s i) (v i))

def term (P : ℝ → ℝ) (u : I → ℝ) (i : I) : E :=
  offset (s i) • (u i • mean (v i) + response P (s i) (v i))

def estimate (P : ℝ → ℝ) (u : I → ℝ) : E :=
  (total s u)⁻¹ • ∑ i, term s v P u i

def certificate (M : ℝ) (l u R b : I → ℝ) : ℝ :=
  (∑ i, offset (s i) * (2 * M * (u i - l i) + R i * b i)) / total s u

theorem mass_pos : 0 < mass s :=
  sum_pos (fun _ _ ↦ sum_pos (fun _ _ ↦ exp_pos _) univ_nonempty) univ_nonempty

theorem balance : mass s • dense s v = numerator s v :=
  smul_inv_smul₀ (mass_pos s).ne' _

theorem dense_bound {M : ℝ} (hv : ∀ i j, ‖v i j‖ ≤ M) : ‖dense s v‖ ≤ M := by
  apply le_of_mul_le_mul_left _ (mass_pos s)
  rw [← norm_smul_of_nonneg (mass_pos s).le, balance, numerator, mass, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
  rw [norm_smul_of_nonneg (exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (hv i j) (exp_pos _).le

omit [Nonempty I] in
theorem mass_le {u : I → ℝ} (hu : ∀ i, z (s i) ≤ u i) : mass s ≤ total s u := by
  refine sum_le_sum fun i _ ↦ ?_
  rw [← Block.mass]
  exact mul_le_mul_of_nonneg_left (hu i) (offset_pos _).le

omit [Nonempty I] in
theorem first_num :
    ∑ i, offset (s i) • (mean (v i) + response id (s i) (v i)) =
    ∑ ij : Sigma J, (exp (avg (s ij.1)) * (1 + dev (s ij.1) ij.2)) • v ij.1 ij.2 := by
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← affine_response, weighted, offset_mean, smul_sum]
  simp only [linear, smul_smul]

/-- Equation (7), directly against the dense attention output. -/
theorem first_bound {M : ℝ} (hv : ∀ i j, ‖v i j‖ ≤ M)
    {u : I → ℝ} (hu : ∀ i, z (s i) ≤ u i) :
    ‖dense s v - first s v u‖ ≤ M * (1 - base s / total s u) := by
  let a : Sigma J → ℝ := fun ij ↦ exp (avg (s ij.1))
  let x : Sigma J → ℝ := fun ij ↦ dev (s ij.1) ij.2
  have ha : ∑ ij, a ij = base s := by
    rw [Fintype.sum_sigma, base]
    refine sum_congr rfl fun i _ ↦ ?_
    change ∑ _ : J i, exp (avg (s i)) = offset (s i)
    rw [sum_const, card_univ, nsmul_eq_mul, offset]
  have hz : ∑ ij, a ij * exp (x ij) = mass s := by
    simp only [Fintype.sum_sigma, a, x, shift_exp, mass]
  have hc : ∑ ij, a ij * x ij = 0 := by
    rw [Fintype.sum_sigma]
    refine sum_eq_zero fun i _ ↦ ?_
    change ∑ j, exp (avg (s i)) * dev (s i) j = 0
    rw [← mul_sum, sum_dev, mul_zero]
  rw [first, first_num, ← ha]
  apply Frontier.first_order a x (fun ij ↦ v ij.1 ij.2) (dense s v)
    (fun _ ↦ (exp_pos _).le) hc (fun ij ↦ hv ij.1 ij.2) (dense_bound s v hv)
    ((mass_pos s).trans_le (mass_le s hu))
  · rw [hz]; exact mass_le s hu
  · rw [hz, balance, Fintype.sum_sigma]
    simp only [a, x, shift_exp, numerator]

/-- Equation (8) from the stated local moment intervals and remainder estimates. -/
theorem centred_bound (P : ℝ → ℝ) {M : ℝ} (hv : ∀ i j, ‖v i j‖ ≤ M)
    {l u R b : I → ℝ} (hl : ∀ i, l i ≤ z (s i)) (hu : ∀ i, z (s i) ≤ u i)
    (hr : ∀ i j, ‖v i j - mean (v i)‖ ≤ R i)
    (hp : ∀ i, avg (fun j ↦ |exp (dev (s i) j) - P (dev (s i) j)|) ≤ b i) :
    ‖dense s v - estimate s v P u‖ ≤ certificate s M l u R b := by
  let A := fun i ↦ offset (s i)
  have pos (i : I) : 0 ≤ A i := (offset_pos _).le
  have h := Frontier.centred (fun i ↦ A i * z (s i)) (fun i ↦ A i * l i)
    (fun i ↦ A i * u i) (fun i ↦ A i * (R i * b i))
    (fun i ↦ ∑ j, exp (s i j) • v i j) (term s v P u) (fun i ↦ mean (v i))
    (dense s v) (M := M) ((mass_pos s).trans_le (mass_le s hu))
    (by simp only [A, Block.mass]; exact balance s v)
    (fun i ↦ mul_le_mul_of_nonneg_left (hl i) (pos i))
    (fun i ↦ mul_le_mul_of_nonneg_left (hu i) (pos i))
  have hm (i : I) : ‖dense s v - mean (v i)‖ ≤ 2 * M :=
    (norm_sub_le _ _).trans ((add_le_add (dense_bound s v hv) (mean_le _ (hv i))).trans_eq
      (by ring))
  specialize h hm
  suffices he : ∀ i, ‖(∑ j, exp (s i j) • v i j) - term s v P u i +
      (A i * u i - A i * z (s i)) • mean (v i)‖ ≤ A i * (R i * b i) by
    refine (h he).trans_eq ?_
    unfold certificate total A
    congr 1
    exact sum_congr rfl fun i _ ↦ by ring
  intro i
  have hlocal := local_error P (s i) (v i) (hr i) (hp i)
  rw [← Block.numerator, term]
  unfold A
  rw [show offset (s i) • weighted (fun j ↦ exp (dev (s i) j)) (v i) -
      offset (s i) • (u i • mean (v i) + response P (s i) (v i)) +
      (offset (s i) * u i - offset (s i) * z (s i)) • mean (v i) =
      offset (s i) • (weighted (fun j ↦ exp (dev (s i) j)) (v i) -
        z (s i) • mean (v i) - response P (s i) (v i)) by module,
      norm_smul_of_nonneg (offset_pos _).le]
  exact mul_le_mul_of_nonneg_left hlocal (offset_pos _).le

end CertifiedAttention.Attention
