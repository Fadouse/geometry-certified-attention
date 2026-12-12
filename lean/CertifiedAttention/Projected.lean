module

public import CertifiedAttention.ValueEscape

/-!
# Theorems 8–9 · Eq. (14) and the Gram identity

`P` denotes an inverse witness `X⁺`, so the full design projector is `X * P`. For the
scan identity `G` need only satisfy the first Penrose equation for `Xᵀ * X`; neither
matrix needs full rank. All norms of rectangular matrices below are operator norms
on Euclidean spaces, via `OLS.op`. The cold weights are extended by zero on hot rows.
-/

@[expose] public section
noncomputable section
namespace CertifiedAttention
open Matrix Values
open scoped Matrix RealInnerProductSpace Classical

namespace OLS
variable {M D V H : Type*} [Fintype M] [Fintype D] [Fintype V] [Fintype H]

omit [Fintype V] in
/-- Theorem 8(i). The normal equations annihilate the entire design projector. -/
theorem projector_kernel (X : Matrix M D ℝ) (P : Matrix D M ℝ) (R : Matrix M V ℝ)
    (h : Xᵀ * R = 0) : Rᵀ * (X * P) = 0 := by
  have hr : Rᵀ * X = 0 := by
    simpa only [transpose_mul, transpose_transpose, transpose_zero] using congrArg transpose h
  rw [← Matrix.mul_assoc, hr, Matrix.zero_mul]

omit [Fintype V] in
/-- Theorem 8(ii). The residual Gram matrix increases by a square in every competing fit. -/
theorem gram_split (X : Matrix M D ℝ) (R : Matrix M V ℝ) (A : Matrix D V ℝ)
    (h : Xᵀ * R = 0) :
    (R + X * A)ᵀ * (R + X * A) = Rᵀ * R + (X * A)ᵀ * (X * A) := by
  obtain ⟨h₁, h₂⟩ := residual_orthogonal X R A h
  rw [transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h₁, h₂, zero_add, add_zero]

omit [Fintype V] in
/-- Theorem 8(ii). Least squares minimizes the residual Gram matrix in Loewner order. -/
theorem gram_optimal (X : Matrix M D ℝ) (R : Matrix M V ℝ) (A : Matrix D V ℝ)
    (h : Xᵀ * R = 0) : ((R + X * A)ᵀ * (R + X * A) - Rᵀ * R).PosSemidef := by
  rw [gram_split X R A h, add_sub_cancel_left]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    posSemidef_conjTranspose_mul_self (X * A)

/-- Theorem 9(i), Eq. (14). `X G Xᵀ = X X⁺` even when the Gram matrix is singular. -/
theorem gram_projector (X : Matrix M D ℝ) (P : Matrix D M ℝ) (G : Matrix D D ℝ)
    (hi : X * P * X = X) (hs : (X * P)ᵀ = X * P)
    (hg : (Xᵀ * X) * G * (Xᵀ * X) = Xᵀ * X) : X * G * Xᵀ = X * P := by
  have hl : Pᵀ * (Xᵀ * X) = X := by rw [← Matrix.mul_assoc, ← transpose_mul, hs, hi]
  have hr : (Xᵀ * X) * P = Xᵀ := by
    simpa only [transpose_mul, transpose_transpose] using congrArg transpose hl
  have he : Pᵀ * ((Xᵀ * X) * G * (Xᵀ * X)) * P = Pᵀ * (Xᵀ * X) * P := by rw [hg]
  rwa [← Matrix.mul_assoc Pᵀ ((Xᵀ * X) * G), ← Matrix.mul_assoc Pᵀ (Xᵀ * X), hl,
    Matrix.mul_assoc (X * G), hr] at he

/-- Euclidean operator represented by a rectangular real matrix. -/
def op (A : Matrix M D ℝ) : Weights D →L[ℝ] Weights M :=
  A.toEuclideanLin.toContinuousLinearMap

/-- Theorems 8–9. Matrix multiplication acts by composition on weight vectors. -/
theorem op_mul (A : Matrix M D ℝ) (B : Matrix D V ℝ) : op (A * B) = op A ∘L op B := by
  ext p j
  exact congrFun (mulVec_mulVec p.ofLp A B).symm j

/-- Theorems 8–9. The Euclidean adjoint is the transpose. -/
theorem op_transpose (A : Matrix M D ℝ) : op Aᵀ = (op A).adjoint := by
  rw [op, ← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_toContinuousLinearMap, op]

/-- Theorem 8(ii). The very spectral factor in Eq. (14) is simultaneously minimal for all heads. -/
theorem spectral_optimal (X : Matrix M D ℝ) (R : Matrix M V ℝ) (A : Matrix D V ℝ)
    (h : Xᵀ * R = 0) (W : Matrix H V ℝ) :
    ‖op (W * Rᵀ)‖ ≤ ‖op (W * (R + X * A)ᵀ)‖ := by
  have hv (v : Weights V) : ‖op R v‖ ≤ ‖op (R + X * A) v‖ := by
    have hz : ⟪op R v, op (X * A) v⟫ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← op_transpose,
        ← ContinuousLinearMap.comp_apply, ← op_mul, (residual_orthogonal X R A h).2]
      simp [op]
    have he : op (R + X * A) = op R + op (X * A) := by simp [op]
    rw [he]
    change ‖op R v‖ ≤ ‖op R v + op (X * A) v‖
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [norm_add_sq_real, hz, mul_zero, add_zero]
      exact le_add_of_nonneg_right (sq_nonneg _))
  have ht (B : Matrix M V ℝ) : ‖op (W * Bᵀ)‖ = ‖op (B * Wᵀ)‖ := by
    rw [← ContinuousLinearMap.adjoint.norm_map (op (W * Bᵀ)), ← op_transpose,
      transpose_mul, transpose_transpose]
  rw [ht, ht, op_mul, op_mul]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun p ↦
    (hv (op Wᵀ p)).trans ((op (R + X * A) ∘L op Wᵀ).le_opNorm p)

/-- Theorem 8(i) and Theorem 9(i), Eq. (14). Identify the Penrose projector with the
orthogonal projection onto the design range. -/
theorem design_projection (X : Matrix M D ℝ) (P : Matrix D M ℝ)
    (hi : X * P * X = X) (hs : (X * P)ᵀ = X * P) (p : Weights M) :
    op (X * P) p = (op X).range.starProjection p := by
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact ⟨op P p, by rw [op_mul]; rfl⟩
  · rintro _ ⟨v, rfl⟩
    change ⟪p - op (X * P) p, op X v⟫ = 0
    have hs' : (op (X * P)).adjoint = op (X * P) := by rw [← op_transpose, hs]
    rw [inner_sub_left, ← ContinuousLinearMap.adjoint_inner_right, hs',
      ← ContinuousLinearMap.comp_apply, ← op_mul, hi, sub_self]

/-- Theorem 9(i), Eq. (14). Removing the fitted weights leaves exactly the same residual. -/
theorem projected_error (X : Matrix M D ℝ) (P : Matrix D M ℝ) (R : Matrix M V ℝ)
    (h : Xᵀ * R = 0) (p : Weights M) :
    op Rᵀ p = op Rᵀ (p - op (X * P) p) := by
  rw [map_sub, ← ContinuousLinearMap.comp_apply, ← op_mul, projector_kernel X P R h]
  simp [op]

/-- Theorem 9(i), Eq. (14). The projected branch for a single segment. -/
theorem projected_spectral (X : Matrix M D ℝ) (P : Matrix D M ℝ) (R : Matrix M V ℝ)
    (h : Xᵀ * R = 0) (W : Matrix H V ℝ) (p : Weights M) :
    ‖op (W * Rᵀ) p‖ ≤ ‖op (W * Rᵀ)‖ * ‖p - op (X * P) p‖ := by
  refine le_trans (le_of_eq ?_) ((op (W * Rᵀ)).le_opNorm (p - op (X * P) p))
  rw [op_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← projected_error X P R h]

/-- Theorem 9(i), Eq. (14). Sum the better of the row and full-design spectral bounds. -/
theorem projected_segments {C : Type*} [Fintype C] (X : C → Matrix M D ℝ)
    (P : C → Matrix D M ℝ) (R : C → Matrix M V ℝ) (p : C → Weights M)
    (h : ∀ c, (X c)ᵀ * R c = 0) (W : Matrix H V ℝ) {O A : Weights V}
    (he : A - O = ∑ c, op (R c)ᵀ (p c)) :
    ‖op W (A - O)‖ ≤ ∑ c, min (∑ j, |p c j| * ‖op W (row (op (R c)ᵀ) j)‖)
      (‖op (W * (R c)ᵀ)‖ * ‖p c - op (X c * P c) (p c)‖) := by
  simp_rw [op_mul W]
  apply Values.projected_certificate (op W) (fun c ↦ op (R c)ᵀ) p
    (fun c ↦ op (X c * P c) (p c)) _ he
  intro c
  rw [← ContinuousLinearMap.comp_apply, ← op_mul, projector_kernel _ _ _ (h c)]
  simp [op]

/-- Theorem 9(i), Eq. (14). Pythagoras on the full segment, including zero hot entries. -/
theorem projected_energy (X : Matrix M D ℝ) (P : Matrix D M ℝ)
    (hi : X * P * X = X) (hs : (X * P)ᵀ = X * P) (p : Weights M) :
    ‖p - op (X * P) p‖ ^ 2 = ‖p‖ ^ 2 - ‖op (X * P) p‖ ^ 2 := by
  have h := (op X).range.norm_sq_eq_add_norm_sq_starProjection p
  rw [Submodule.starProjection_orthogonal_val] at h
  rw [design_projection X P hi hs]
  linarith

/-- Theorem 9(i), Eq. (14), Gram identity. The quadratic form uses only the scan moment `Xᵀ p`. -/
theorem gram_energy (X : Matrix M D ℝ) (P : Matrix D M ℝ) (G : Matrix D D ℝ)
    (hi : X * P * X = X) (hs : (X * P)ᵀ = X * P)
    (hg : (Xᵀ * X) * G * (Xᵀ * X) = Xᵀ * X) (p : Weights M) :
    ‖p - op (X * P) p‖ ^ 2 = ‖p‖ ^ 2 - ⟪op Xᵀ p, op G (op Xᵀ p)⟫ := by
  have h : ⟪op (X * P) p, p⟫ = ‖op (X * P) p‖ ^ 2 := by
    rw [design_projection X P hi hs]
    exact (op X).range.re_inner_starProjection_eq_normSq p
  rw [projected_energy X P hi hs, ← h, ← gram_projector X P G hi hs hg,
    op_mul (X * G), op_mul X G, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, real_inner_comm p, ← ContinuousLinearMap.adjoint_inner_left,
    ← op_transpose]

/-- Theorem 9(i), Eq. (14), Algorithm 1. The existing unnormalized moment divided by `Z` is
`Xᵀ p` at every cold mask. -/
theorem scan_moment (X : Matrix M D ℝ) (w : M → ℝ) (Z : ℝ) (k : D) :
    op Xᵀ (WithLp.toLp 2 (fun j ↦ w j / Z)) k = (∑ j, w j * X j k) / Z := by
  change (Xᵀ *ᵥ (fun j ↦ w j / Z)) k = _
  rw [mulVec_transpose, vecMul, dotProduct, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ ↦ div_mul_eq_mul_div _ _ _

end OLS

namespace Values
variable {J V H : Type*} [Fintype J] [Fintype V] [Fintype H]

/-- Theorem 9(i), Eq. (14). The exact gain over subtracting any fitted vector. -/
theorem projection_split (K : Submodule ℝ (Weights J)) (p y : Weights J) (hy : y ∈ K) :
    ‖p - y‖ ^ 2 = ‖p - K.starProjection p‖ ^ 2 + ‖K.starProjection p - y‖ ^ 2 := by
  have hz := Submodule.starProjection_inner_eq_zero p _ (K.sub_mem (K.starProjection_apply_mem p) hy)
  calc
    _ = ‖(p - K.starProjection p) + (K.starProjection p - y)‖ ^ 2 := by rw [sub_add_sub_cancel]
    _ = _ := by rw [norm_add_sq_real, hz, mul_zero, add_zero]

/-- Theorem 9(i), Eq. (14). The centring mean includes all zero extensions. -/
theorem flat_split [Nonempty J] (p : Weights J) :
    ‖p‖ ^ 2 = ‖p - flat p‖ ^ 2 + ‖flat p‖ ^ 2 := by
  have hz : ⟪p - flat p, ones J⟫ = 0 := by
    rw [inner_sub_left, flat, real_inner_smul_left]
    simp [ones, PiLp.inner_apply, EuclideanSpace.norm_eq, Fintype.card_ne_zero]
  have ht : ⟪p - flat p, flat p⟫ = 0 := by
    unfold flat at hz ⊢
    rw [real_inner_smul_right, hz, mul_zero]
  conv_lhs => rw [← sub_add_cancel p (flat p)]
  rw [norm_add_sq_real, ht, mul_zero, add_zero]

/-- Theorem 9(i), Eq. (14). With an intercept, full projection beats centring, which beats
no subtraction. The two statements need not be strict. -/
theorem nested [Nonempty J] (K : Submodule ℝ (Weights J)) (h1 : ones J ∈ K) (p : Weights J) :
    ‖p - K.starProjection p‖ ≤ ‖p - flat p‖ ∧ ‖p - flat p‖ ≤ ‖p‖ := by
  have hf : flat p ∈ K := K.smul_mem _ h1
  constructor
  · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), projection_split K p _ hf]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    exact (le_add_of_nonneg_right (sq_nonneg ‖flat p‖)).trans_eq (flat_split p).symm

/-- Theorem 9(i), Eq. (14). Precisely which of the two norm gains are strict. -/
theorem nested_strict [Nonempty J] (K : Submodule ℝ (Weights J)) (h1 : ones J ∈ K)
    (p : Weights J) :
    (‖p - K.starProjection p‖ < ‖p - flat p‖ ↔ K.starProjection p ≠ flat p) ∧
    (‖p - flat p‖ < ‖p‖ ↔ flat p ≠ 0) := by
  have hf : flat p ∈ K := K.smul_mem _ h1
  constructor
  · rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), projection_split K p _ hf,
      lt_add_iff_pos_right, sq_pos_iff, norm_ne_zero_iff, sub_ne_zero]
  · rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), flat_split p, lt_add_iff_pos_right,
      sq_pos_iff, norm_ne_zero_iff]

/-- Theorem 9(i), Eq. (14). On a wholly cold segment the affine Taylor terms disappear;
this assertion concerns the unmasked exponential. -/
theorem curvature (K : Submodule ℝ (Weights J)) (h1 : ones J ∈ K) (s : Weights J)
    (hs : s ∈ K) (a : ℝ) :
    Kᗮ.starProjection (a • WithLp.toLp 2 (fun j ↦ Real.exp (s j))) =
      a • Kᗮ.starProjection (WithLp.toLp 2 (fun j ↦ Real.exp (s j) - 1 - s j)) := by
  have hz : Kᗮ.starProjection (ones J + s) = 0 := by
    rw [Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_eq_self_iff.mpr (K.add_mem h1 hs), sub_self]
  have he : (WithLp.toLp 2 (fun j ↦ Real.exp (s j) - 1 - s j) : Weights J) =
      WithLp.toLp 2 (fun j ↦ Real.exp (s j)) - (ones J + s) := by
    ext j
    simp [ones, sub_add_eq_sub_sub]
  rw [map_smul, he, map_sub, hz, sub_zero]

/-- Theorem 9(ii), Eq. (14). Equality in the spectral bound is exactly the top right
singular-space equation. It includes zero weights and the zero operator. -/
theorem leading_iff (A : Weights J →L[ℝ] Weights H) (v : Weights J) :
    ‖A v‖ = ‖A‖ * ‖v‖ ↔ A.adjoint (A v) = ‖A‖ ^ 2 • v := by
  constructor
  · intro he
    have h := A.adjoint.le_opNorm (A v)
    rw [ContinuousLinearMap.adjoint.norm_map, he] at h
    by_contra hn
    have hp := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn))
    rw [norm_sub_sq_real, real_inner_smul_right, ContinuousLinearMap.adjoint_inner_left,
      real_inner_self_eq_norm_sq, he, norm_smul_of_nonneg (sq_nonneg _)] at hp
    linarith [pow_le_pow_left₀ (norm_nonneg _) h 2]
  · intro he
    have h := A.adjoint_inner_left v (A v)
    rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (by rw [mul_pow, h])

/-- Theorem 9(ii), Eq. (14). For positive top singular value the leading right space is
orthogonal to every design direction killed by the operator. -/
theorem leading_orthogonal (A : Weights J →L[ℝ] Weights H) (K : Submodule ℝ (Weights J))
    (hk : ∀ x ∈ K, A x = 0) (ha : 0 < ‖A‖) (v : Weights J)
    (hv : A.adjoint (A v) = ‖A‖ ^ 2 • v) : v ∈ Kᗮ := by
  intro x hx
  have h := A.adjoint_inner_right x (A v)
  rw [hv, real_inner_smul_right, hk x hx, inner_zero_left] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ ha.ne')

/-- Theorem 9(ii), Eq. (14). At fixed design and weights, a rank-one residual attains any
prescribed spectral factor through any nonzero output map. -/
theorem rank_one_sharp (K : Submodule ℝ (Weights J)) (W : Weights V →L[ℝ] Weights H)
    (z : Weights V) (hz : W z ≠ 0) (p : Weights J) (hp : p - K.starProjection p ≠ 0)
    {s : ℝ} (hs : 0 ≤ s) : ∃ R : Weights J →L[ℝ] Weights V,
    (∀ x ∈ K, R x = 0) ∧ ‖W ∘L R‖ = s ∧ ‖W (R p)‖ = s * ‖p - K.starProjection p‖ := by
  let r := p - K.starProjection p
  let y := (s / (‖W z‖ * ‖r‖)) • z
  have hr : 0 < ‖r‖ := norm_pos_iff.mpr hp
  have hw : 0 < ‖W z‖ := norm_pos_iff.mpr hz
  have hy : ‖W y‖ * ‖r‖ = s := by
    rw [show y = _ from rfl, map_smul, norm_smul_of_nonneg (by positivity)]
    field_simp
  have hk : ∀ x ∈ K, ⟪r, x⟫ = 0 := fun x hx ↦ Submodule.starProjection_inner_eq_zero p x hx
  refine ⟨InnerProductSpace.rankOne ℝ y r, ?_, ?_, ?_⟩
  · intro x hx
    rw [InnerProductSpace.rankOne_apply, hk x hx, zero_smul]
  · rw [InnerProductSpace.comp_rankOne, InnerProductSpace.norm_rankOne, hy]
  · have hi : ⟪r, p⟫ = ‖r‖ ^ 2 := by
      conv_lhs => rhs; rw [← sub_add_cancel p (K.starProjection p)]
      rw [inner_add_right, hk _ (K.starProjection_apply_mem p), add_zero]
      exact real_inner_self_eq_norm_sq r
    rw [InnerProductSpace.rankOne_apply, hi, map_smul, norm_smul_of_nonneg (sq_nonneg _), ← hy]
    change ‖r‖ ^ 2 * ‖W y‖ = ‖W y‖ * ‖r‖ * ‖r‖
    ring

end Values

namespace OLS
variable {M D V H : Type*} [Fintype M] [Fintype D] [Fintype V] [Fintype H]

/-- Theorem 9(i), Eq. (14). The nested bounds for a design with an intercept column. -/
theorem projected_chain [Nonempty M] (X : Matrix M D ℝ) (P : Matrix D M ℝ)
    (hi : X * P * X = X) (hs : (X * P)ᵀ = X * P) (h1 : ones M ∈ (op X).range)
    (p : Weights M) : ‖p - op (X * P) p‖ ≤ ‖p - flat p‖ ∧ ‖p - flat p‖ ≤ ‖p‖ := by
  rw [design_projection X P hi hs]
  exact nested _ h1 p

/-- Theorem 9(ii), Eq. (14). The equality criterion for the actual segment error. -/
theorem projected_sharp_iff (X : Matrix M D ℝ) (P : Matrix D M ℝ) (R : Matrix M V ℝ)
    (h : Xᵀ * R = 0) (W : Matrix H V ℝ) (p : Weights M) :
    let A := op (W * Rᵀ)
    let v := p - op (X * P) p
    ‖A p‖ = ‖A‖ * ‖v‖ ↔ A.adjoint (A v) = ‖A‖ ^ 2 • v := by
  have he : op (W * Rᵀ) p = op (W * Rᵀ) (p - op (X * P) p) := by
    rw [op_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← projected_error X P R h]
  dsimp only
  rw [he, leading_iff]

/-- Theorem 9(i), Eq. (14), Algorithm 1. Normalization by seven gives weights proportional to
`(1,2,4)` on keys `(-1,0,1)`. Removing the heaviest row triples the projected norm; removing
the lightest instead gives zero. -/
theorem eviction_example :
    let X : Matrix (Fin 3) (Fin 2) ℝ := !![-1, 1; 0, 1; 1, 1]
    let P : Matrix (Fin 2) (Fin 3) ℝ := !![-1/2, 0, 1/2; 1/3, 1/3, 1/3]
    let energy := fun p : Fin 3 → ℝ ↦ ‖WithLp.toLp 2 p - op (X * P) (WithLp.toLp 2 p)‖ ^ 2
    X * P * X = X ∧ (X * P)ᵀ = X * P ∧ energy ![1, 2, 4] = 1/6 ∧
      energy ![1, 2, 0] = 9/6 ∧ energy ![0, 2, 4] = 0 := by
  have he (A : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 3 → ℝ) :
      ‖WithLp.toLp 2 p - op A (WithLp.toLp 2 p)‖ ^ 2 = ∑ j, (p j - (A *ᵥ p) j) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp only [Real.norm_eq_abs, sq_abs]
    rfl
  dsimp only
  rw [he, he, he]
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_succ]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_succ]
  · norm_num [mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_succ]

end OLS
end CertifiedAttention
