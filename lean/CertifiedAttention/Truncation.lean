module

public import CertifiedAttention.Geometry

/-!
# Low-rank approximation without a singular-value inequality

Project onto the column space of the proposed approximation. The diagonal
of this projector consists of weights in [0,1] with total at most the rank
budget. The same weights yield the nuclear and squared Frobenius tails.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Truncation
open Matrix Finset Real
open scoped Matrix

variable {D J : Type*} [Fintype D] [Fintype J] [DecidableEq D]
  {P : Matrix D D ℝ}

structure Projector (A : Matrix D D ℝ) : Prop where
  symm : Aᵀ = A
  idem : A * A = A

theorem range_projector (X : Matrix D D ℝ) :
    ∃ P, Projector P ∧ P * X = X ∧ P.trace = (X.rank : ℝ) := by
  let e := EuclideanSpace.basisFun D ℝ
  let b := e.toBasis
  let W := LinearMap.range (toLin b b X)
  let f := W.starProjection.toLinearMap
  have hf : LinearMap.IsProj W f :=
    ⟨W.starProjection_apply_mem, fun _ h ↦ Submodule.starProjection_eq_self_iff.mpr h⟩
  refine ⟨LinearMap.toMatrix b b f, ⟨?_,?_⟩, ?_, ?_⟩
  · have h : LinearMap.adjoint f = f := W.starProjection_isSymmetric.adjoint_eq
    rw [← conjTranspose_eq_transpose_of_trivial, ← LinearMap.toMatrix_adjoint e e, h]
  · apply (toLin b b).injective
    apply LinearMap.ext
    intro x
    rw [toLin_mul_apply b b b, toLin_toMatrix]
    exact hf.map_id _ (hf.map_mem x)
  · apply (toLin b b).injective
    apply LinearMap.ext
    intro x
    rw [toLin_mul_apply b b b, toLin_toMatrix]
    exact hf.map_id _ ⟨x, rfl⟩
  · rw [← LinearMap.trace_eq_matrix_trace, hf.trace, rank_eq_finrank_range_toLin X b b]

theorem Projector.compl (h : Projector P) : Projector (1-P) := by
  constructor
  · rw [transpose_sub, transpose_one, h.symm]
  · rw [sub_mul, one_mul, mul_sub, mul_one, h.idem, sub_self, sub_zero]

omit [DecidableEq D] in
theorem Projector.nonneg (h : Projector P) (i : D) : 0 ≤ P i i := by
  have he : Pᵀ * P = P := by rw [h.symm, h.idem]
  nth_rw 1 [← he]
  simp only [Matrix.mul_apply, transpose_apply]
  exact sum_nonneg fun j _ ↦ mul_self_nonneg _

theorem Projector.le_one (h : Projector P) (i : D) : P i i ≤ 1 := by
  have := h.compl.nonneg i
  rwa [Matrix.sub_apply, one_apply_eq, sub_nonneg] at this

omit [DecidableEq D] in
theorem Projector.norm_sq (h : Projector P) (B : Matrix D J ℝ) :
    frobSq (P * B) = (Bᵀ * (P * B)).trace := by
  rw [frobSq, transpose_mul, h.symm, Matrix.mul_assoc, ← Matrix.mul_assoc P, h.idem]

theorem Projector.contract (h : Projector P) (B : Matrix D J ℝ) :
    frobSq ((1-P) * B) ≤ frobSq B := by
  have hn := frobSq_nonneg (P * B)
  rw [h.norm_sq] at hn
  rw [h.compl.norm_sq, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, trace_sub, frobSq]
  exact sub_le_self _ hn

variable {d : ℕ} (l : Fin d)

def tail (s : Fin d → ℝ) := ∑ i ∈ Ici l, s i

theorem weighted_tail {s p : Fin d → ℝ} (hs : Antitone s) (hs₀ : 0 ≤ s l)
    (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) (ht : ∑ i, p i ≤ (l.val:ℝ)) :
    tail l s ≤ ∑ i, (1-p i)*s i := by
  have hcount : ∑ i : Fin d, (if i < l then (1:ℝ) else 0) = l.val := by
    rw [← sum_filter, show univ.filter (fun i ↦ i < l) = Iio l by ext; simp]
    simp [Fin.card_Iio]
  have ha : ∑ i : Fin d, (p i - if i < l then 1 else 0) * s l ≤ 0 := by
    rw [← sum_mul, sum_sub_distrib, hcount]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hs₀
  have hb : tail l s = ∑ i : Fin d, if l ≤ i then s i else 0 := by
    rw [← sum_filter, show univ.filter (fun i ↦ l ≤ i) = Ici l by ext; simp]
    rfl
  rw [hb]
  refine le_trans ?_ (add_le_of_nonpos_right ha)
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  rcases lt_or_ge i l with h|h
  · rw [ite_eq_left h, ite_eq_right (not_le_of_gt h)]
    nlinarith [mul_nonneg (sub_nonneg.mpr (h1 i)) (sub_nonneg.mpr (hs h.le))]
  · rw [ite_eq_right (not_lt_of_ge h), ite_eq_left h]
    nlinarith [mul_nonneg (h0 i) (sub_nonneg.mpr (hs h))]

/-- The residual of every rank-l approximation dominates the squared Frobenius tail. -/
theorem score_lower {s : Fin d → ℝ} (hs : Antitone s) (hn : ∀ i, 0 ≤ s i)
    (X : Matrix (Fin d) (Fin d) ℝ) (hx : X.rank ≤ l.val) :
    tail l (fun i ↦ s i ^ 2) ≤ frobSq (diagonal s - X) := by
  obtain ⟨P,h,he,ht⟩ := range_projector X
  have h0 : (1-P)*X = 0 := by rw [sub_mul, one_mul, he, sub_self]
  refine le_trans ?_ (h.contract (diagonal s - X))
  rw [mul_sub, h0, sub_zero, h.compl.norm_sq, diagonal_transpose]
  have hsq : Antitone fun i ↦ s i ^ 2 :=
    fun i _ hij ↦ pow_le_pow_left₀ (hn _) (hs hij) _
  refine (weighted_tail l hsq (sq_nonneg _) h.nonneg h.le_one
    (ht.le.trans (by exact_mod_cast hx))).trans_eq ?_
  simp only [trace, diag_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.sub_apply,
    one_apply_eq]
  exact sum_congr rfl fun i _ ↦ by ring

/-- The factor bound applies to any common factor width, including a redundant one. -/
theorem factor_lower {s : Fin d → ℝ} (hs : Antitone s) (hn : ∀ i, 0 ≤ s i)
    (X : Matrix (Fin d) (Fin d) ℝ) (hx : X.rank ≤ l.val)
    (B C : Matrix (Fin d) J ℝ) (heq : diagonal s - X = B * Cᵀ) :
    tail l s ^ 2 ≤ frobSq B * frobSq C := by
  obtain ⟨P,h,he,ht⟩ := range_projector X
  have h0 : (1-P)*X = 0 := by rw [sub_mul, one_mul, he, sub_self]
  have ht' : tail l s ≤ ((1-P) * diagonal s).trace := by
    refine (weighted_tail l hs (hn _) h.nonneg h.le_one
      (ht.le.trans (by exact_mod_cast hx))).trans_eq ?_
    simp only [trace, diag_apply, Matrix.mul_diagonal, Matrix.sub_apply, one_apply_eq]
  have htr : ((1-P) * diagonal s).trace = (Cᵀ * ((1-P)*B)).trace := by
    rw [trace_mul_comm Cᵀ, Matrix.mul_assoc, ← heq, mul_sub, h0, sub_zero]
  rw [htr] at ht'
  exact (pow_le_pow_left₀ (sum_nonneg fun i _ ↦ hn i) ht' 2).trans
    ((trace_cauchy _ _).trans ((mul_le_mul_of_nonneg_left
      (h.contract B) (frobSq_nonneg C)).trans_eq (mul_comm _ _)))

end CertifiedAttention.Truncation
