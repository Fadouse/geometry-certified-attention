module

public import CertifiedAttention.Potential

/-!
# Theorem 3 · Eq. (7)

`Qᵀ Q` is the query second moment, `K Kᵀ` the key covariance and `R Rᵀ` the ellipsoid shape.
The map `T` sends the ellipsoid to the unit ball. Explicit singular frames avoid choosing
vectors at repeated or zero singular values. In `Axes`, `s` lists singular values, not their
squares.
-/

@[expose] public section
noncomputable section
namespace CertifiedAttention
open Matrix Real
open scoped Matrix
variable {D J I : Type*} [Fintype D] [Fintype J] [Fintype I]

def frobSq (A : Matrix D J ℝ) := (Aᵀ * A).trace

/-- Theorem 3, Eq. (7). The trace formula for squared Frobenius norm equals the entrywise sum of
squares. -/
theorem frobSq_sum (A : Matrix D J ℝ) : frobSq A = ∑ j, ∑ i, A i j ^ 2 := by
  simp [frobSq, trace, Matrix.mul_apply, sq]

/-- Theorem 3, Eq. (7). The squared factor norm is nonnegative. -/
theorem frobSq_nonneg (A : Matrix D J ℝ) : 0 ≤ frobSq A := by
  rw [frobSq_sum]; positivity

/-- Theorem 3, Eq. (7). Apply Cauchy–Schwarz to the Frobenius pairing. -/
theorem trace_cauchy (A B : Matrix D J ℝ) :
    (Aᵀ * B).trace ^ 2 ≤ frobSq A * frobSq B := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : J × D ↦ A p.2 p.1)
    (fun p ↦ B p.2 p.1)
  rw [frobSq_sum, frobSq_sum]
  simpa [trace, Matrix.mul_apply, Fintype.sum_prod_type] using h

variable [DecidableEq D]

/-- Theorem 3, Eq. (7). An orthogonal change of coordinates preserves the factor norm. -/
theorem frobSq_orthogonal (A : Matrix J D ℝ) (U : Matrix D D ℝ) (hu : U * Uᵀ = 1) :
    frobSq (A * U) = frobSq A := by
  rw [frobSq, transpose_mul, trace_mul_comm, Matrix.mul_assoc, ← Matrix.mul_assoc U,
    hu, Matrix.one_mul, trace_mul_comm, frobSq]

/-- Theorems 3 and 6, Eqs. (7), (11). An explicit singular frame turns the nuclear sum into a trace
pairing. -/
theorem schatten_factor (A : Matrix D J ℝ) (B : Matrix J D ℝ)
    (U V : Matrix D D ℝ) (s : D → ℝ) (hu : U * Uᵀ = 1) (hv : V * Vᵀ = 1)
    (hs : Uᵀ * (A * B) * V = diagonal s) : (∑ i, s i) ^ 2 ≤ frobSq A * frobSq B := by
  have h := trace_cauchy (Aᵀ * U) (B * V)
  rw [transpose_mul, transpose_transpose, ← Matrix.mul_assoc, Matrix.mul_assoc Uᵀ,
    hs, trace_diagonal, frobSq_orthogonal _ _ hu, frobSq_orthogonal _ _ hv] at h
  rwa [frobSq, transpose_transpose, trace_mul_comm] at h

omit [DecidableEq D] in
/-- Theorem 3, Eq. (7). Average the quadratic containment. The ellipsoid need not be centred at the
mean: `c` is the offset in its unit-ball coordinates. -/
theorem containment_trace (T K : Matrix D D ℝ) (x : I → D → ℝ) (w : I → ℝ)
    (c : D → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hx : ∑ i, w i • x i = 0) (hk : K * Kᵀ = ∑ i, w i • vecMulVec (x i) (x i))
    (hc : ∀ i, (T *ᵥ x i + c) ⬝ᵥ (T *ᵥ x i + c) ≤ 1) : frobSq (T * K) ≤ 1 := by
  have hmean : ∑ i, w i * ((T *ᵥ x i) ⬝ᵥ c) = 0 := by
    have h : (T *ᵥ ∑ i, w i • x i) ⬝ᵥ c = 0 := by rw [hx, mulVec_zero, zero_dotProduct]
    simpa only [mulVec_sum, mulVec_smul, sum_dotProduct, smul_dotProduct, smul_eq_mul] using h
  have hsq : 0 ≤ c ⬝ᵥ c := Finset.sum_nonneg (fun i _ ↦ mul_self_nonneg (c i))
  have hpoint (i : I) : w i * ((T *ᵥ x i) ⬝ᵥ (T *ᵥ x i)) +
      2 * (w i * ((T *ᵥ x i) ⬝ᵥ c)) ≤ w i := by
    have h := hc i
    rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm c (T *ᵥ x i)] at h
    nlinarith [mul_le_mul_of_nonneg_left h (hw i), mul_nonneg (hw i) hsq]
  have havg := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hpoint i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hmean, ht, mul_zero, add_zero] at havg
  rw [frobSq, trace_mul_comm, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc K, hk]
  simpa only [Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_smul, Matrix.smul_mul,
    vecMulVec_mul, mul_vecMulVec, vecMul_transpose, trace_sum, trace_smul, trace_vecMulVec,
    smul_eq_mul] using havg

/-- Theorem 3, Eq. (7). The nuclear floor for a finite law and an arbitrary enclosing ellipsoid. -/
theorem ellipsoid_floor (Q R T K U V : Matrix D D ℝ) (s : D → ℝ)
    (x : I → D → ℝ) (w : I → ℝ) (c : D → ℝ)
    (hinv : R * T = 1) (hu : U * Uᵀ = 1) (hv : V * Vᵀ = 1)
    (hs : Uᵀ * (Q * K) * V = diagonal s)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) (hx : ∑ i, w i • x i = 0)
    (hk : K * Kᵀ = ∑ i, w i • vecMulVec (x i) (x i))
    (hc : ∀ i, (T *ᵥ x i + c) ⬝ᵥ (T *ᵥ x i + c) ≤ 1) :
    ∑ i, s i ≤ √((Qᵀ * Q * (R * Rᵀ)).trace) := by
  have hfac : (Q * R) * (T * K) = Q * K := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, hinv, Matrix.one_mul]
  have h := schatten_factor (Q * R) (T * K) U V s hu hv (by rwa [hfac])
  have hcap := containment_trace T K x w c hw ht hx hk hc
  have hsq := h.trans (mul_le_of_le_one_right (frobSq_nonneg _) hcap)
  have htr : frobSq (Q * R) = (Qᵀ * Q * (R * Rᵀ)).trace := by
    rw [frobSq, transpose_mul, Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [htr] at hsq
  exact (le_abs_self _).trans ((sqrt_sq_eq_abs _).symm.le.trans (sqrt_le_sqrt hsq))

/-! In the whitened principal frame the two atoms on axis `i` are opposite
points at radius `√(ν sᵢ)`, each of mass `sᵢ/(2ν)`. Here `sᵢ = √μᵢ`. -/
namespace Axes
variable (s : D → ℝ)

def radius (i : D) := √((∑ j, s j) * s i)
def weight (i : D) := s i / (2 * ∑ j, s j)
def point (i j : D) := if j = i then radius s i else 0

variable [Nonempty D]

omit [DecidableEq D] in
/-- Theorem 3, Eq. (7). The two opposite atoms per axis have total mass one over all axes. -/
theorem total (h : ∀ i, 0 < s i) : ∑ i, (weight s i + weight s i) = 1 := by
  have hv : 0 < ∑ i, s i := Finset.sum_pos (fun i _ ↦ h i) Finset.univ_nonempty
  rw [Finset.sum_add_distrib, weight_sum, ← add_div]; field_simp; ring
where
  weight_sum : ∑ i, weight s i = (∑ i, s i) / (2 * ∑ i, s i) := (Finset.sum_div _ _ _).symm

omit [Nonempty D] in
/-- Theorem 3, Eq. (7). Each opposite pair cancels in the first moment. -/
theorem centered (j : D) :
    ∑ i, (weight s i * point s i j + weight s i * -point s i j) = 0 := by simp

/-- Theorem 3, Eq. (7). The principal-coordinate covariance is the diagonal of squared singular
values. -/
theorem covariance (h : ∀ i, 0 < s i) (j k : D) :
    ∑ i, (weight s i * (point s i j * point s i k) +
      weight s i * ((-point s i j) * (-point s i k))) = diagonal (fun i ↦ s i ^ 2) j k := by
  have hv : 0 < ∑ i, s i := Finset.sum_pos (fun i _ ↦ h i) Finset.univ_nonempty
  rw [Finset.sum_eq_single j]
  · by_cases hkj : k = j
    · subst k
      simp only [point, ite_true, neg_mul_neg, diagonal_apply_eq, weight]
      simp only [← sq, radius,
        sq_sqrt (mul_pos hv (h j)).le]
      field_simp; ring
    · simp [point, hkj, diagonal_apply_ne _ (Ne.symm hkj)]
  · intro i _ hi; simp [point, Ne.symm hi]
  · simp

/-- Theorem 3, Eq. (7). Each axis atom saturates the defining quadratic inequality. -/
theorem boundary (h : ∀ i, 0 < s i) (i : D) :
    ∑ j, point s i j ^ 2 / ((∑ k, s k) * s j) = 1 := by
  have hv : 0 < ∑ j, s j := Finset.sum_pos (fun j _ ↦ h j) Finset.univ_nonempty
  rw [Finset.sum_eq_single i]
  · simp [point, radius, sq_sqrt (mul_pos hv (h i)).le, (mul_pos hv (h i)).ne']
  · intro j _ hj; simp [point, hj]
  · simp

omit [Nonempty D] in
/-- Theorem 3, Eq. (7). The extremal shape has trace equal to the squared nuclear sum. -/
theorem attainment : (diagonal (fun i ↦ (∑ j, s j) * s i)).trace = (∑ j, s j) ^ 2 := by
  rw [trace_diagonal, ← Finset.mul_sum, sq]

end Axes
end CertifiedAttention
