module

public import CertifiedAttention.Geometry
public import CertifiedAttention.Normalization
public import CertifiedAttention.Allocation

/-!
# Theorems 8–9 · Eqs. (13)–(14)

In `OLS`, `X` is a possibly rank-deficient design with an optional intercept, `Y` is the value
matrix and `P` is a generalized inverse. In `Values`, `R` maps coefficient vectors to residual
combinations and `W` is any output projection. No injectivity of `W` is needed.
-/

@[expose] public section
noncomputable section
namespace CertifiedAttention
namespace OLS
open Matrix
open scoped Matrix
variable {M D V H : Type*} [Fintype M] [Fintype D] [Fintype V] [Fintype H]

omit [Fintype V] in
/-- Theorem 8(i). The two Penrose equations needed here say that `X P` is the orthogonal projector
onto the design range. -/
theorem normal (X : Matrix M D ℝ) (P : Matrix D M ℝ) (Y : Matrix M V ℝ)
    (hi : X * P * X = X) (hs : (X * P)ᵀ = X * P) :
    Xᵀ * (X * (P * Y) - Y) = 0 := by
  have h := congrArg Matrix.transpose hi
  rw [transpose_mul, hs] at h
  rw [Matrix.mul_sub, ← Matrix.mul_assoc X P Y, ← Matrix.mul_assoc, h, sub_self]

omit [Fintype V] in
/-- Theorem 8(i–ii). Every change in the fitted values is orthogonal to the residual. -/
theorem residual_orthogonal (X : Matrix M D ℝ) (R : Matrix M V ℝ) (A : Matrix D V ℝ)
    (h : Xᵀ * R = 0) : (X * A)ᵀ * R = 0 ∧ Rᵀ * (X * A) = 0 := by
  have ha : (X * A)ᵀ * R = 0 := by
    rw [transpose_mul, Matrix.mul_assoc, h, Matrix.mul_zero]
  refine ⟨ha, ?_⟩
  simpa only [transpose_mul, transpose_transpose, transpose_zero] using congrArg Matrix.transpose ha

/-- Theorem 8(ii). The projected squared error splits exactly for every output matrix. -/
theorem pythagoras (X : Matrix M D ℝ) (R : Matrix M V ℝ) (A : Matrix D V ℝ)
    (h : Xᵀ * R = 0) (W : Matrix H V ℝ) :
    frobSq ((R + X * A) * Wᵀ) = frobSq (R * Wᵀ) + frobSq (X * A * Wᵀ) := by
  obtain ⟨h₁, h₂⟩ := residual_orthogonal X R A h
  have hcross (B C : Matrix M V ℝ) (hv : Bᵀ * C = 0) : (B * Wᵀ)ᵀ * (C * Wᵀ) = 0 := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Bᵀ, hv, Matrix.zero_mul, Matrix.mul_zero]
  rw [frobSq, Matrix.add_mul, transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    hcross _ _ h₁, hcross _ _ h₂, zero_add, add_zero, trace_add]
  rfl

/-- Theorem 8(ii). The same least-squares coefficients minimize every projected Frobenius loss. -/
theorem simultaneous (X : Matrix M D ℝ) (P : Matrix D M ℝ) (Y : Matrix M V ℝ)
    (hi : X * P * X = X) (hs : (X * P)ᵀ = X * P) (W : Matrix H V ℝ) (B : Matrix D V ℝ) :
    frobSq ((X * (P * Y) - Y) * Wᵀ) ≤ frobSq ((X * B - Y) * Wᵀ) := by
  have h := pythagoras X _ (B - P * Y) (normal X P Y hi hs) W
  rw [Matrix.mul_sub, show X * (P * Y) - Y + (X * B - X * (P * Y)) = X * B - Y by abel] at h
  rw [h]
  exact le_add_of_nonneg_right (frobSq_nonneg _)

/-- Theorem 8(ii). The trace comparison holds for every positive semidefinite output metric. -/
theorem metric_optimal (X : Matrix M D ℝ) (R : Matrix M V ℝ) (A : Matrix D V ℝ)
    (h : Xᵀ * R = 0) {G : Matrix V V ℝ} (hg : G.PosSemidef) :
    (R * G * Rᵀ).trace ≤ ((R + X * A) * G * (R + X * A)ᵀ).trace := by
  obtain ⟨h₁, h₂⟩ := residual_orthogonal X R A h
  have hc (B C : Matrix M V ℝ) (he : Cᵀ * B = 0) : (B * G * Cᵀ).trace = 0 := by
    rw [trace_mul_cycle, he, Matrix.zero_mul, trace_zero]
  have hp := (hg.mul_mul_conjTranspose_same (X * A)).trace_nonneg
  rw [conjTranspose_eq_transpose_of_trivial] at hp
  rw [transpose_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    trace_add, trace_add, trace_add, hc _ _ h₁, hc _ _ h₂, zero_add, add_zero]
  exact le_add_of_nonneg_right hp

end OLS

namespace Values
open Finset Real
variable {J C : Type*} [Fintype J] [Fintype C]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev Weights (J : Type*) := EuclideanSpace ℝ J

def row (R : Weights J →L[ℝ] E) (j : J) : E := R (EuclideanSpace.basisFun J ℝ j)

def ones (J : Type*) : Weights J := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))

def flat (p : Weights J) : Weights J := ((∑ j, p j) / Fintype.card J) • ones J

/-- Theorem 9(i), Eq. (13). Expand a residual operator in the canonical orthonormal basis. -/
theorem row_expansion (R : Weights J →L[ℝ] E) (p : Weights J) :
    R p = ∑ j, p j • row R j := by
  simpa only [map_sum, map_smul, EuclideanSpace.basisFun_repr, row] using
    congrArg R ((EuclideanSpace.basisFun J ℝ).sum_repr p).symm

/-- Theorem 9(i), Eq. (14). Zero row sum annihilates the constant part of the weights. -/
theorem flat_kernel (R : Weights J →L[ℝ] E) (p : Weights J) (h : ∑ j, row R j = 0) :
    R (flat p) = 0 := by
  rw [flat, map_smul, row_expansion]
  simp [ones, h]

/-- Theorem 9(i), Eq. (14). Take the better row or spectral bound for one segment. -/
theorem segment (W : E →L[ℝ] F) (R : Weights J →L[ℝ] E) (p t : Weights J)
    (ht : R t = 0) : ‖W (R p)‖ ≤ min (∑ j, |p j| * ‖W (row R j)‖)
      (‖W.comp R‖ * ‖p - t‖) := by
  apply le_min
  · rw [row_expansion, map_sum]
    refine (norm_sum_le _ _).trans_eq ?_
    simp only [map_smul, norm_smul, Real.norm_eq_abs]
  · simpa only [ContinuousLinearMap.comp_apply, map_sub, ht, map_zero, sub_zero] using
      (W.comp R).le_opNorm (p - t)

/-- Theorem 9(i), Eq. (14). Extend `p` by zero on hot entries. Subtract any vector killed by
the residual: the design projection (`OLS.projected_segments` in `Projected`), a constant
(`flat_kernel`), or zero for arbitrary residuals. -/
theorem projected_certificate (W : E →L[ℝ] F) (R : C → Weights J →L[ℝ] E)
    (p t : C → Weights J) (ht : ∀ c, R c (t c) = 0) {O A : E}
    (he : A - O = ∑ c, R c (p c)) :
    ‖W (A - O)‖ ≤ ∑ c, min (∑ j, |p c j| * ‖W (row (R c) j)‖)
      (‖W.comp (R c)‖ * ‖p c - t c‖) := by
  rw [he, map_sum]
  exact (norm_sum_le _ _).trans (sum_le_sum fun c _ ↦ segment W _ _ _ (ht c))

/-- Theorem 9(i), Eq. (14). A common row bound gives the uncentered ℓ¹/ℓ² corollary. -/
theorem projected_max (W : E →L[ℝ] F) (R : C → Weights J →L[ℝ] E) (p : C → Weights J)
    (M : C → ℝ) (hm : ∀ c j, ‖W (row (R c) j)‖ ≤ M c) {O A : E}
    (he : A - O = ∑ c, R c (p c)) :
    ‖W (A - O)‖ ≤ ∑ c, min ((∑ j, |p c j|) * M c) (‖W.comp (R c)‖ * ‖p c‖) := by
  refine (projected_certificate W R p (fun _ ↦ 0) (by simp) he).trans ?_
  apply sum_le_sum
  intro c _
  rw [sub_zero, sum_mul]
  exact min_le_min (sum_le_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (hm c j) (abs_nonneg _))) le_rfl

omit [Fintype J] in
/-- Theorem 9(i), Eq. (13). The exact part cancels, leaving only the weighted residuals. -/
theorem linear_error (base : E) (U V : C → Weights J →L[ℝ] E) (p : C → Weights J) :
    (base + ∑ c, U c (p c)) - (base + ∑ c, V c (p c)) = ∑ c, (U c - V c) (p c) := by
  simp [sum_sub_distrib]

end Values
end CertifiedAttention
