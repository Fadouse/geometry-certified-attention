module

public import CertifiedAttention.Ellipsoid

/-!
# Singular frames, including the null space

Diagonalize SᵀS, normalize the nonzero columns of S in this basis and
extend just those columns to an orthonormal basis. The eigenvalues are
taken in decreasing order before taking square roots.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Spectrum
open Real Matrix Gauge
open scoped RealInnerProductSpace Matrix

variable {d : ℕ}
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def frame (b : OrthonormalBasis (Fin d) ℝ (Space d)) : Mat d :=
  Matrix.of (fun i j ↦ b j i)

def col (A : Mat d) (i : Fin d) : Space d := WithLp.toLp 2 (fun j ↦ A j i)

theorem pairing (A : Mat d) (i j : Fin d) :
    ⟪col A i, col A j⟫ = (Aᵀ * A) i j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rfl

theorem orthogonal (b : OrthonormalBasis (Fin d) ℝ (Space d)) :
    (frame b)ᵀ * frame b = 1 := by
  ext i j
  rw [← pairing, Matrix.one_apply]
  exact b.inner_eq_ite i j

theorem diagonalize {A : Mat d} (h : A.IsHermitian) :
    ∃ (V : Mat d) (a : Fin d → ℝ), Vᵀ * V = 1 ∧ Antitone a ∧ Vᵀ * A * V = diagonal a := by
  let H := isSymmetric_toEuclideanLin_iff.mpr h
  let b := H.eigenvectorBasis finrank_euclideanSpace_fin
  let a := H.eigenvalues finrank_euclideanSpace_fin
  have hv (j : Fin d) : A *ᵥ (b j).ofLp = a j • (b j).ofLp := by
    have hj := H.apply_eigenvectorBasis finrank_euclideanSpace_fin j
    exact congrArg WithLp.ofLp hj
  have he : A * frame b = frame b * diagonal a := by
    ext i j
    rw [mul_diagonal]
    change (A *ᵥ (b j).ofLp) i = b j i * a j
    rw [hv, Pi.smul_apply,smul_eq_mul,mul_comm]
  refine ⟨frame b,a,orthogonal b,H.eigenvalues_antitone _,?_⟩
  rw [Matrix.mul_assoc, he, ← Matrix.mul_assoc, orthogonal, one_mul]

theorem complete (A : Mat d) (a : Fin d → ℝ) (ha : Aᵀ * A = diagonal a) :
    ∃ U : Mat d, Uᵀ * U = 1 ∧ A = U * diagonal (fun i ↦ √(a i)) := by
  let f := col A
  have hnorm (i : Fin d) : ‖f i‖ = √(a i) := by
    have h : ‖f i‖^2 = a i := by
      rw [← real_inner_self_eq_norm_sq, pairing, ha, diagonal_apply_eq]
    rw [← h, sqrt_sq (norm_nonneg _)]
  let v := fun i ↦ (‖f i‖)⁻¹ • f i
  let I := {i | f i ≠ 0}
  have ho : Orthonormal ℝ (I.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪v i, v j⟫ = _
    by_cases h : i = j
    · subst j
      have hi : ‖f i‖ ≠ 0 := norm_ne_zero_iff.mpr i.property
      rw [ite_eq_left rfl, real_inner_self_eq_norm_sq]
      simp [v,norm_smul,hi]
    · have hij : i.val ≠ j.val := fun he ↦ h (Subtype.ext he)
      rw [ite_eq_right h]
      unfold v f
      rw [inner_smul_left,inner_smul_right,pairing,ha,diagonal_apply_ne _ hij,mul_zero,mul_zero]
  obtain ⟨b,hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq finrank_euclideanSpace
  refine ⟨frame b, orthogonal b, ?_⟩
  have hx (j : Fin d) : √(a j) • b j = f j := by
    rw [← hnorm]
    by_cases hj : f j = 0
    · simp [hj]
    · rw [hb j hj]
      exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hj) _
  ext i j
  rw [mul_diagonal, mul_comm]
  exact (congrArg (fun x : Space d ↦ x i) (hx j)).symm

theorem svd (S : Mat d) :
    ∃ (U V : Mat d) (s : Fin d → ℝ), U * Uᵀ = 1 ∧ V * Vᵀ = 1 ∧
      Antitone s ∧ (∀ i, 0 ≤ s i) ∧ Uᵀ * (S * V) = diagonal s := by
  have hh : (Sᵀ * S).IsHermitian := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using isHermitian_conjTranspose_mul_self S
  obtain ⟨V,a,hv,ha,hd⟩ := diagonalize hh
  have he : (S * V)ᵀ * (S * V) = diagonal a := by
    rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Vᵀ, hd]
  obtain ⟨U,hu,heq⟩ := complete _ _ he
  refine ⟨U,V,fun i ↦ √(a i),mul_eq_one_comm.mp hu,mul_eq_one_comm.mp hv,
    fun i j h ↦ sqrt_le_sqrt (ha h),fun _ ↦ sqrt_nonneg _,?_⟩
  rw [heq, ← Matrix.mul_assoc, hu, one_mul]

end CertifiedAttention.Spectrum
