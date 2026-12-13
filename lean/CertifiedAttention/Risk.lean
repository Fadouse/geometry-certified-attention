module

public import CertifiedAttention.Gauge

/-!
# Score and certificate risks for independent laws

The joint law is a product measure. Finite coordinate second moments suffice,
with arbitrary first moments and no finite-support restriction.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Risk
open Matrix Real Finset MeasureTheory Gauge
open scoped Matrix

variable {D J X Y : Type*} [Fintype D] [Fintype J] [MeasurableSpace X] [MeasurableSpace Y]

structure Second (μ : Measure X) (q : X → D → ℝ) (M : Matrix D D ℝ) : Prop where
  integrable : ∀ i j, Integrable (fun x ↦ q x i * q x j) μ
  entry : ∀ i j, ∫ x, q x i * q x j ∂μ = M i j

variable {μ : Measure X} {ν : Measure Y} {q : X → D → ℝ} {k : Y → D → ℝ}
  {Q K M N : Matrix D D ℝ}

theorem expansion (u v : D → ℝ) :
    (u ⬝ᵥ v)^2 = ∑ i, ∑ j, u i * u j * (v i * v j) := by
  simp only [sq, dotProduct, Finset.sum_mul, Finset.mul_sum]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

theorem Second.linear_integrable (hq : Second μ q M) (v : D → ℝ) :
    Integrable (fun x ↦ (q x ⬝ᵥ v)^2) μ := by
  simp only [expansion]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (hq.integrable i j).mul_const _

theorem Second.linear (hq : Second μ q M) (v : D → ℝ) :
    ∫ x, (q x ⬝ᵥ v)^2 ∂μ = v ⬝ᵥ (M *ᵥ v) := by
  simp only [expansion]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (hq.integrable i j).mul_const _)]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ (fun j _ ↦ (hq.integrable i j).mul_const _)]
  exact sum_congr rfl fun j _ ↦ by rw [integral_mul_const, hq.entry]; ring

def normSq (v : J → ℝ) := v ⬝ᵥ v

theorem normSq_columns (B : Matrix D J ℝ) (u : D → ℝ) :
    normSq (Bᵀ *ᵥ u) = ∑ j, (u ⬝ᵥ (fun i ↦ B i j))^2 := by
  simp [normSq, mulVec_transpose, dotProduct, vecMul, sq]

theorem Second.norm (hq : Second μ q (Qᵀ * Q)) (B : Matrix D J ℝ) :
    ∫ x, normSq (Bᵀ *ᵥ q x) ∂μ = frobSq (Q * B) := by
  simp only [normSq_columns]
  rw [integral_finsetSum univ (fun j _ ↦ hq.linear_integrable (fun i ↦ B i j)), frobSq_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [hq.linear, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp [dotProduct, mulVec, Matrix.mul_apply, sq]

theorem Second.spread (hq : Second μ q (Qᵀ * Q)) (K : Matrix D D ℝ) :
    ∫ x, q x ⬝ᵥ ((K * Kᵀ) *ᵥ q x) ∂μ = frobSq (Q * K) := by
  simpa only [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, normSq] using
    hq.norm K

theorem Second.joint (hq : Second μ q M) (hk : Second ν k N) (A : Matrix D D ℝ) :
    Integrable (fun z ↦ (q z.1 ⬝ᵥ (A *ᵥ k z.2))^2) (μ.prod ν) := by
  simp only [expansion]
  simp only [mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ ?_
  convert ((hq.integrable i j).mul_prod (hk.integrable a b)).mul_const (A i b * A j a) using 1
  funext z
  ring

variable [SFinite μ] [SFinite ν]

theorem score_integral (hq : Second μ q (Qᵀ * Q)) (hk : Second ν k (K * Kᵀ))
    (A : Matrix D D ℝ) :
    ∫ z, (q z.1 ⬝ᵥ (A *ᵥ k z.2))^2 ∂μ.prod ν = frobSq (Q * A * K) := by
  rw [integral_prod_symm _ (hq.joint hk _)]
  have hk' : Second ν k ((Kᵀ)ᵀ * Kᵀ) := by rwa [transpose_transpose]
  have h := hk'.norm (Q*A)ᵀ
  rw [transpose_transpose, show frobSq (Kᵀ * (Q*A)ᵀ) = frobSq (Q*A*K) by
    rw [← transpose_mul, frobSq, transpose_transpose, trace_mul_comm, frobSq]] at h
  rw [← h]
  congr 1
  funext y
  dsimp only
  rw [hq.linear, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
      mulVec_mulVec, normSq]

theorem factor_integral (hq : Second μ q (Qᵀ * Q)) (hk : Second ν k (K * Kᵀ))
    (B C : Matrix D J ℝ) :
    ∫ z, normSq (Bᵀ *ᵥ q z.1) * normSq (Cᵀ *ᵥ k z.2) ∂μ.prod ν =
      frobSq (Q * B) * frobSq (Kᵀ * C) := by
  have hk' : Second ν k ((Kᵀ)ᵀ * Kᵀ) := by rwa [transpose_transpose]
  rw [integral_prod_mul (fun x ↦ normSq (Bᵀ *ᵥ q x)) (fun y ↦ normSq (Cᵀ *ᵥ k y)),
    hq.norm B, hk'.norm C]


variable {d : ℕ} {u : X → Fin d → ℝ} {w : Y → Fin d → ℝ}
  {F G : Mat d} {s : Fin d → ℝ}

def error (μ : Measure X) (ν : Measure Y) (u : X → Fin d → ℝ) (w : Y → Fin d → ℝ)
    (A : Mat d) := √(∫ z, (u z.1 ⬝ᵥ ((1-A) *ᵥ w z.2))^2 ∂μ.prod ν)

def width (μ : Measure X) (ν : Measure Y) (u : X → Fin d → ℝ) (w : Y → Fin d → ℝ)
    (B C : Matrix (Fin d) J ℝ) :=
  √(∫ z, normSq (Bᵀ *ᵥ u z.1) * normSq (Cᵀ *ᵥ w z.2) ∂μ.prod ν)

open Truncation in
/-- Equation (3) with both minimizations over actual expected losses. -/
theorem minima (hq : Second μ u (Fᵀ * F)) (hk : Second ν w (G * Gᵀ))
    (hf : IsUnit F.det) (hg : IsUnit G.det) (hs : F*G = diagonal s)
    (h : Antitone s) (hn : ∀ i, 0 ≤ s i) (l : Fin d) :
    IsLeast {a | ∃ (m : ℕ) (A : Mat d) (B C : Matrix (Fin d) (Fin m) ℝ),
      A.rank ≤ l.val ∧ 1-A = B*Cᵀ ∧ width μ ν u w B C = a} (tail l s) ∧
    IsLeast {a | ∃ A : Mat d, A.rank ≤ l.val ∧ error μ ν u w A = a}
      (√(tail l (fun i ↦ s i^2))) := by
  obtain ⟨L,R,_,_,_,hall⟩ := simultaneous hf hg hn hs
  obtain ⟨ha,he,hf',hs'⟩ := hall l
  refine ⟨⟨⟨d,_,_,_,ha,he,?_⟩, ?_⟩, ⟨⟨_,ha,?_⟩, ?_⟩⟩
  · rw [width, factor_integral hq hk]; exact hf'
  · rintro _ ⟨_,A,B,C,hA,hBC,rfl⟩
    rw [width, factor_integral hq hk]
    exact minimum_factor hs h hn l A hA B C hBC
  · rw [error, score_integral hq hk]; exact hs'
  · rintro _ ⟨A,hA,rfl⟩
    rw [error, score_integral hq hk]
    exact minimum_score hs h hn l A hA

end CertifiedAttention.Risk
