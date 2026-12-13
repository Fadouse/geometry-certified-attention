module

public import CertifiedAttention.Spectrum

/-!
# Theorem 1 in the original moment and shape matrices

Construct the positive square roots and singular frames from the moments.
The nuclear sum is taken over singular values of the actual product of
square roots. The enclosing matrix need not commute with either moment.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Canonical
open Finset Real Matrix MeasureTheory Gauge
open scoped MatrixOrder Matrix

variable {d : ℕ} {P K M : Mat d} {s : Fin d → ℝ}

def sqrtM (P : Mat d) := CFC.sqrt P

def Singular (P K : Mat d) (s : Fin d → ℝ) :=
  Antitone s ∧ (∀ i, 0 ≤ s i) ∧ ∃ U V : Mat d, U*Uᵀ = 1 ∧ V*Vᵀ = 1 ∧
    Uᵀ * (sqrtM P * sqrtM K) * V = diagonal s

theorem exists_singular (P K : Mat d) : ∃ s, Singular P K s := by
  obtain ⟨U,V,s,hu,hv,ha,hn,hs⟩ := Spectrum.svd (sqrtM P * sqrtM K)
  exact ⟨s,ha,hn,U,V,hu,hv,by rw [Matrix.mul_assoc]; exact hs⟩

theorem roots (hp : P.PosSemidef) :
    (sqrtM P)ᵀ * sqrtM P = P ∧ sqrtM P * (sqrtM P)ᵀ = P := by
  have hs : (sqrtM P)ᵀ = sqrtM P := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (CFC.sqrt_nonneg P).posSemidef.isHermitian.eq
  rw [hs, ← sq, sqrtM, CFC.sq_sqrt P hp.nonneg]
  exact ⟨rfl,rfl⟩

theorem factors (hp : P.PosSemidef) (hk : K.PosSemidef) (hs : Singular P K s) :
    ∃ F G : Mat d, Fᵀ*F = P ∧ G*Gᵀ = K ∧ F*G = diagonal s := by
  obtain ⟨U,V,hu,hv,he⟩ := hs.2.2
  obtain ⟨h₁,h₂,h₃⟩ := Ellipsoid.orient U V hu hv he
  exact ⟨_,_,h₁.trans (roots hp).1, h₂.trans (roots hk).2,h₃⟩

theorem unit_left {F : Mat d} (h : Fᵀ*F = P) (hp : P.PosDef) : IsUnit F.det := by
  have hdet := (Matrix.isUnit_iff_isUnit_det P).mp hp.isUnit
  rw [← h, det_mul, det_transpose, isUnit_iff_ne_zero, mul_ne_zero_iff] at hdet
  exact isUnit_iff_ne_zero.mpr hdet.1

theorem unit_right {G : Mat d} (h : G*Gᵀ = K) (hk : K.PosDef) : IsUnit G.det := by
  have hdet := (Matrix.isUnit_iff_isUnit_det K).mp hk.isUnit
  rw [← h,det_mul,det_transpose,isUnit_iff_ne_zero, mul_ne_zero_iff] at hdet
  exact isUnit_iff_ne_zero.mpr hdet.1

theorem positive (hp : P.PosDef) (hk : K.PosDef) (hs : Singular P K s) :
    ∀ i, 0 < s i := by
  obtain ⟨F,G,hF,hG,hfg⟩ := factors hp.posSemidef hk.posSemidef hs
  have hdet : (diagonal s).det ≠ 0 := by
    rw [← hfg, det_mul]
    exact (IsUnit.mul (unit_left hF hp) (unit_right hG hk)).ne_zero
  rw [det_diagonal] at hdet
  exact fun i ↦ lt_of_le_of_ne (hs.2.1 i)
    (Ne.symm (prod_ne_zero_iff.mp hdet i (mem_univ i)))

theorem quadratic (T : Mat d) (x : Fin d → ℝ) :
    (T *ᵥ x) ⬝ᵥ (T *ᵥ x) = x ⬝ᵥ ((Tᵀ*T) *ᵥ x) := by
  rw [← mulVec_mulVec, dotProduct_mulVec x Tᵀ, vecMul_transpose]

theorem shape (hm : M.PosDef) :
    ∃ R T : Mat d, R * T = 1 ∧ R * Rᵀ = M ∧ Tᵀ * T = M⁻¹ := by
  obtain ⟨h₁,h₂⟩ := roots hm.posSemidef
  refine ⟨sqrtM M, (sqrtM M)⁻¹, mul_nonsing_inv _ (unit_left h₁ hm), h₂, ?_⟩
  rw [transpose_nonsing_inv, ← Matrix.mul_inv_rev, h₂]

variable {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype I]
  {μ : Measure X} {ν : Measure Y} {q : X → Fin d → ℝ} {k : Y → Fin d → ℝ}

theorem second_psd (hp : Risk.Second μ q P) : P.PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · rw [IsHermitian,conjTranspose_eq_transpose_of_trivial]
    ext i j
    rw [transpose_apply, ← hp.entry, ← hp.entry]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  · intro v
    rw [star_trivial, ← hp.linear]
    exact integral_nonneg fun _ ↦ sq_nonneg _

theorem covariance_psd (x : I → Fin d → ℝ) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : K = ∑ i, w i • vecMulVec (x i) (x i)) : K.PosSemidef := by
  rw [h]
  apply posSemidef_sum
  intro i _
  have hi := posSemidef_vecMulVec_self_star (x i)
  rw [star_trivial] at hi
  exact hi.smul (hw i)

/-- Theorem 1(i) for an arbitrary query law and a finite centred block.
Here c is the displacement of the mean from the proposed centre. -/
theorem floor (hp : Risk.Second μ q P) (hs : Singular P K s)
    (x : I → Fin d → ℝ) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hx : ∑ i, w i • x i = 0) (hk : K = ∑ i, w i • vecMulVec (x i) (x i))
    (hm : M.PosDef) (c : Fin d → ℝ)
    (hc : ∀ i, (x i + c) ⬝ᵥ (M⁻¹ *ᵥ (x i + c)) ≤ 1) :
    (∑ i, s i) ≤ √((P*M).trace) ∧
    (∑ i, s i) = √(Ellipsoid.effective s) * √(∫ t, q t ⬝ᵥ (K *ᵥ q t) ∂μ) := by
  obtain ⟨F,G,hF,hG,hfg⟩ := factors (second_psd hp) (covariance_psd x w hw hk) hs
  obtain ⟨R,T,hrt,hR,hT⟩ := shape hm
  have hp' : Risk.Second μ q (Fᵀ*F) := by rwa [hF]
  have h := Ellipsoid.floor hp' hfg hs.2.1 R T x w (T *ᵥ c) hrt hw ht hx (hG.trans hk)
    (fun i ↦ by rw [← mulVec_add, quadratic, hT]; exact hc i)
  rwa [hF,hG,hR] at h


/-- A 2d-atom law with covariance K and a positive definite attaining shape. -/
theorem sharp [NeZero d] (hp : P.PosDef) (hk : K.PosDef) (hs : Singular P K s) :
    ∃ (M : Mat d) (w : Fin d × Bool → ℝ) (x : Fin d × Bool → Fin d → ℝ),
      M.PosDef ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ (∑ i, w i • x i) = 0 ∧
      (∑ i, w i • vecMulVec (x i) (x i)) = K ∧
      (∀ i, x i ⬝ᵥ (M⁻¹ *ᵥ x i) = 1) ∧ (P*M).trace = (∑ i, s i)^2 := by
  obtain ⟨F,G,hF,hG,hfg⟩ := factors hp.posSemidef hk.posSemidef hs
  obtain ⟨R,T,x,hrt,hw,ht,hx,hk',hb,he⟩ :=
    Ellipsoid.sharp (unit_left hF hp) hfg (positive hp hk hs)
  have hd : R.det ≠ 0 := by
    have h := congrArg Matrix.det hrt
    rw [det_mul,det_one] at h
    exact left_ne_zero_of_mul_eq_one h
  have hps : (R*Rᵀ).PosSemidef := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_self_mul_conjTranspose R
  refine ⟨R*Rᵀ,Ellipsoid.prob s,x,hps.posDef_iff_det_ne_zero.mpr ?_,hw,ht,hx,
    hk'.trans hG,?_,by rwa [← hF]⟩
  · rw [det_mul,det_transpose]
    exact mul_ne_zero hd hd
  · intro i
    rw [Matrix.mul_inv_rev, ← transpose_nonsing_inv, Matrix.inv_eq_right_inv hrt,
      ← quadratic, hb]

open Truncation in
/-- Simultaneous loss minima under independent laws with positive definite moments. -/
theorem minima [SFinite μ] [SFinite ν] (hP : P.PosDef) (hK : K.PosDef)
    (hq : Risk.Second μ q P) (hk : Risk.Second ν k K) (hs : Singular P K s) (l : Fin d) :
    IsLeast {a | ∃ (m : ℕ) (A : Mat d) (B C : Matrix (Fin d) (Fin m) ℝ),
      A.rank ≤ l.val ∧ 1-A = B*Cᵀ ∧ Risk.width μ ν q k B C = a} (tail l s) ∧
    IsLeast {a | ∃ A : Mat d, A.rank ≤ l.val ∧ Risk.error μ ν q k A = a}
      (√(tail l (fun i ↦ s i^2))) := by
  obtain ⟨F,G,hF,hG,hfg⟩ := factors hP.posSemidef hK.posSemidef hs
  exact Risk.minima (by rwa [hF]) (by rwa [hG])
    (unit_left hF hP) (unit_right hG hK) hfg hs.1 hs.2.1 l

/-- The balanced frames are independent of the truncation rank. -/
theorem all_ranks (hp : P.PosDef) (hk : K.PosDef) (hs : Singular P K s) :
    ∃ F G L R : Mat d, Fᵀ*F = P ∧ G*Gᵀ = K ∧ L * Rᵀ = 1 ∧
      Lᵀ * P * L = diagonal s ∧ Rᵀ * K * R = diagonal s ∧
      ∀ l : Fin d, let A := L * keep l * Rᵀ
                   let B := L * drop l
                   let C := R * drop l
                   A.rank ≤ l.val ∧ 1-A = B*Cᵀ ∧ factor F G B C = Truncation.tail l s ∧
                   score F G A = √(Truncation.tail l (fun i ↦ s i ^ 2)) := by
  obtain ⟨F,G,hF,hG,hfg⟩ := factors hp.posSemidef hk.posSemidef hs
  obtain ⟨L,R,h0,h1,h2,h⟩ :=
    simultaneous (unit_left hF hp) (unit_right hG hk) hs.2.1 hfg
  rw [hF] at h1
  rw [hG] at h2
  exact ⟨F,G,L,R,hF,hG,h0,h1,h2,h⟩

end CertifiedAttention.Canonical
