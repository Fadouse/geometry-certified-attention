module

public import CertifiedAttention.Risk

/-!
# The effective rank and equality case of Theorem 1(i)

The principal coordinates are pulled back to the original space. The
attaining law has the required covariance, lies on the boundary pointwise
and has exactly the claimed expected squared half-width.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Ellipsoid
open Matrix Real Finset MeasureTheory Axes Gauge
open scoped Matrix

variable {d : ℕ} {Q K : Mat d} {s : Fin d → ℝ}

/-- The two Gram factors can absorb any singular frames, including repeated values. -/
theorem orient (U V : Mat d) (hu : U * Uᵀ = 1) (hv : V * Vᵀ = 1)
    (hs : Uᵀ * (Q * K) * V = diagonal s) :
    (Uᵀ * Q)ᵀ * (Uᵀ * Q) = Qᵀ * Q ∧ (K*V)*(K*V)ᵀ = K*Kᵀ ∧
    (Uᵀ*Q)*(K*V) = diagonal s := by
  refine ⟨?_,?_,?_⟩
  · rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc U, hu, one_mul]
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V, hv, one_mul]
  · simpa only [Matrix.mul_assoc] using hs

def effective (s : Fin d → ℝ) :=
  if (∑ i, s i ^ 2) = 0 then 1 else (∑ i, s i)^2 / (∑ i, s i ^ 2)

theorem effective_identity (hn : ∀ i, 0 ≤ s i) :
    √(effective s) * √(∑ i, s i ^ 2) = ∑ i, s i := by
  have hh : 0 ≤ ∑ i, s i ^ 2 := by positivity
  have hn' : 0 ≤ ∑ i, s i := sum_nonneg fun i _ ↦ hn i
  unfold effective
  split
  next h =>
    have h0 : ∀ i, s i = 0 := fun i ↦ sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp h i (mem_univ _))
    simp [h0]
  next h =>
    rw [Real.sqrt_div (sq_nonneg _), div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr
      (lt_of_le_of_ne hh (Ne.symm h))), Real.sqrt_sq hn']

theorem floor {I X : Type*} [Fintype I] [MeasurableSpace X] {μ : Measure X}
    {q : X → Fin d → ℝ} (hq : Risk.Second μ q (Qᵀ * Q))
    (hs : Q*K = diagonal s) (hn : ∀ i, 0 ≤ s i)
    (R T : Mat d) (x : I → Fin d → ℝ) (w : I → ℝ) (c : Fin d → ℝ)
    (hinv : R*T = 1) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hx : ∑ i, w i • x i = 0) (hk : K*Kᵀ = ∑ i, w i • vecMulVec (x i) (x i))
    (hc : ∀ i, (T *ᵥ x i + c) ⬝ᵥ (T *ᵥ x i + c) ≤ 1) :
    (∑ i, s i) ≤ √((Qᵀ * Q * (R * Rᵀ)).trace) ∧
    (∑ i, s i) = √(effective s) * √(∫ t, q t ⬝ᵥ ((K*Kᵀ) *ᵥ q t) ∂μ) := by
  refine ⟨ellipsoid_floor Q R T K 1 1 s x w c hinv (by simp) (by simp)
    (by simpa using hs) hw ht hx hk hc, ?_⟩
  rw [hq.spread, hs, diag_sq, effective_identity hn]

def atom (s : Fin d → ℝ) (i : Fin d × Bool) :=
  if i.2 then point s i.1 else -point s i.1

def prob (s : Fin d → ℝ) (i : Fin d × Bool) := weight s i.1

theorem centred (s : Fin d → ℝ) : ∑ i, prob s i • atom s i = 0 := by
  simp [Fintype.sum_prod_type, prob, atom]

variable [NeZero d]

theorem covariance (hn : ∀ i, 0 < s i) :
    ∑ i, prob s i • vecMulVec (atom s i) (atom s i) =
      diagonal s * (diagonal s)ᵀ := by
  rw [diagonal_transpose, diagonal_mul_diagonal]
  ext j k
  simpa only [Fintype.sum_prod_type, Fintype.sum_bool, prob, atom, Bool.false_eq_true,
    ite_false, ite_true, Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply,
    Pi.neg_apply, smul_eq_mul, sq] using Axes.covariance s hn j k

theorem unit (hn : ∀ i, 0 < s i) (i : Fin d × Bool) :
    let y := (diagonal (fun j ↦ (radius s j)⁻¹)) *ᵥ atom s i
    y ⬝ᵥ y = 1 := by
  have hv := sum_pos (s := univ) (fun j _ ↦ hn j) univ_nonempty
  have h : (∑ j, ((radius s j)⁻¹ * point s i.1 j)^2) = 1 := by
    refine Eq.trans (sum_congr rfl fun j _ ↦ ?_) (boundary s hn i.1)
    rw [mul_pow, inv_pow, radius, sq_sqrt (mul_pos hv (hn j)).le, div_eq_inv_mul]
  rcases i with ⟨i,b⟩
  cases b <;> simpa [atom, dotProduct, mulVec_diagonal, sq] using h

/-- An explicit law with the prescribed covariance and an explicit ellipsoid
in the original, possibly anisotropic, coordinates. -/
theorem sharp (hq : IsUnit Q.det) (hs : Q*K = diagonal s) (hn : ∀ i, 0 < s i) :
    ∃ (R T : Mat d) (x : Fin d × Bool → Fin d → ℝ),
      R*T = 1 ∧ (∀ i, 0 ≤ prob s i) ∧ (∑ i, prob s i) = 1 ∧
      (∑ i, prob s i • x i) = 0 ∧
      (∑ i, prob s i • vecMulVec (x i) (x i)) = K*Kᵀ ∧
      (∀ i, (T *ᵥ x i) ⬝ᵥ (T *ᵥ x i) = 1) ∧
      (Qᵀ * Q * (R * Rᵀ)).trace = (∑ i, s i)^2 := by
  let D := diagonal (radius s)
  let W := diagonal (fun j ↦ (radius s j)⁻¹)
  have hv : 0 < ∑ j, s j := sum_pos (fun j _ ↦ hn j) univ_nonempty
  have hr (i : Fin d) : 0 < radius s i := Real.sqrt_pos.mpr (mul_pos hv (hn i))
  have hd : D * W = 1 := by
    simp [D, W, diagonal_mul_diagonal, (hr _).ne']
  have hk : Q⁻¹ * diagonal s = K := by
    rw [← hs, ← Matrix.mul_assoc, nonsing_inv_mul _ hq, one_mul]
  refine ⟨Q⁻¹ * D, W * Q, fun i ↦ Q⁻¹ *ᵥ atom s i, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc D, hd, one_mul, nonsing_inv_mul _ hq]
  · intro i
    exact (div_pos (hn i.1) (by positivity : 0 < 2 * ∑ j, s j)).le
  · simpa only [Fintype.sum_prod_type, Fintype.sum_bool, prob] using Axes.total s hn
  · simp only [← Matrix.mulVec_smul, ← Matrix.mulVec_sum, centred, mulVec_zero]
  · have hh : Q⁻¹ * (∑ i, prob s i • vecMulVec (atom s i) (atom s i)) * (Q⁻¹)ᵀ =
        K * Kᵀ := by
      rw [covariance hn, ← Matrix.mul_assoc, hk, Matrix.mul_assoc, ← transpose_mul, hk]
    simpa only [Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_smul, Matrix.smul_mul,
      vecMulVec_mul, mul_vecMulVec, vecMul_transpose] using hh
  · intro i
    rw [← mulVec_mulVec, mulVec_mulVec _ Q, mul_nonsing_inv _ hq, one_mulVec]
    exact unit hn i
  · have hD : Q * (Q⁻¹ * D) = D := by
      rw [← Matrix.mul_assoc, mul_nonsing_inv _ hq, one_mul]
    rw [Matrix.mul_assoc Qᵀ, ← Matrix.mul_assoc Q, hD, trace_mul_comm, Matrix.mul_assoc,
        ← transpose_mul, hD]
    have he (i : Fin d) : radius s i * radius s i = (∑ j, s j) * s i :=
      Real.mul_self_sqrt (mul_pos hv (hn i)).le
    simp only [D, diagonal_transpose, diagonal_mul_diagonal, he]
    exact Axes.attainment s

omit [NeZero d] in
theorem ratio (I : Finset (Fin d)) (s : Fin d → ℝ) :
    (∑ i ∈ I, s i)^2 ≤ (I.card:ℝ) * (∑ i ∈ I, s i^2) := by
  simpa using sum_mul_sq_le_sq_mul_sq I (fun _ ↦ (1:ℝ)) s

omit [NeZero d] in
theorem rank_ratio (s : Fin d → ℝ) :
    (∑ i, s i)^2 ≤ ((diagonal s).rank:ℝ) * frobSq (diagonal s) := by
  classical
  rw [rank_diagonal, Fintype.card_subtype, diag_sq]
  have h := ratio (univ.filter fun i ↦ s i ≠ 0) s
  have h1 (i : Fin d) : (if s i ≠ 0 then s i else 0) = s i := by by_cases h : s i = 0 <;> simp [h]
  have h2 (i : Fin d) : (if s i ≠ 0 then s i^2 else 0) = s i^2 := by by_cases h : s i = 0 <;> simp [h]
  simpa only [sum_filter, h1, h2] using h

omit [NeZero d] in
theorem tail_ratio (l : Fin d) (s : Fin d → ℝ) :
    (Truncation.tail l s)^2 ≤ ((d-l.val : ℕ):ℝ) * Truncation.tail l (fun i ↦ s i^2) := by
  simpa only [Truncation.tail, Fin.card_Ici] using ratio (Ici l) s

end CertifiedAttention.Ellipsoid
