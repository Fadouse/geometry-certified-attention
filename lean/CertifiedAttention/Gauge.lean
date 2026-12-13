module

public import CertifiedAttention.Truncation

/-!
# Simultaneous minimizers for both score objectives (Theorem 1(ii))

Use the factors Q = Φᵀ M_Q^(1/2), K = M_K^(1/2) Ψ. Thus the two second
moments are QᵀQ and KKᵀ and QK is diagonal. The same invertible coordinates
work at all ranks, including zero.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Gauge
open Matrix Finset Real Truncation
open scoped Matrix

variable {d : ℕ} {J : Type*} [Fintype J]
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

def score (Q K A : Mat d) := √(frobSq (Q * (1-A) * K))
def factor (Q K : Mat d) (B C : Matrix (Fin d) J ℝ) :=
  √(frobSq (Q * B) * frobSq (Kᵀ * C))

def keep (l : Fin d) : Mat d := diagonal (fun i ↦ if i < l then 1 else 0)
def drop (l : Fin d) : Mat d := diagonal (fun i ↦ if l ≤ i then 1 else 0)
def root (s : Fin d → ℝ) : Mat d := diagonal (fun i ↦ √(s i))

theorem keep_rank (l : Fin d) : (keep l).rank = l.val := by
  classical
  rw [keep, rank_diagonal, Fintype.card_subtype]
  convert Fin.card_Iio l using 2
  ext i
  simp

theorem split (l : Fin d) : keep l + drop l * (drop l)ᵀ = 1 := by
  rw [keep, drop, diagonal_transpose, diagonal_mul_diagonal, diagonal_add, ← diagonal_one]
  apply congrArg diagonal
  funext i
  rcases lt_or_ge i l with h|h
  · simp [h, not_le_of_gt h]
  · simp [h, not_lt_of_ge h]

theorem square {s : Fin d → ℝ} (hn : ∀ i, 0 ≤ s i) : root s * (root s)ᵀ = diagonal s := by
  simp [root, diagonal_mul_diagonal, Real.mul_self_sqrt, hn]

theorem diag_sq (f : Fin d → ℝ) :
    frobSq (diagonal f) = ∑ i, f i ^ 2 := by
  simp [frobSq, diagonal_mul_diagonal, sq]

theorem tail_norm {s : Fin d → ℝ} (hn : ∀ i, 0 ≤ s i) (l : Fin d) :
    frobSq (root s * drop l) = tail l s := by
  rw [root, drop, diagonal_mul_diagonal, diag_sq, tail,
    show Ici l = univ.filter (fun i ↦ l ≤ i) by ext; simp, sum_filter]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases h : l ≤ i <;> simp [h, sq_sqrt (hn i)]

theorem product_norm {s : Fin d → ℝ} (hn : ∀ i, 0 ≤ s i) (l : Fin d) :
    frobSq ((root s * drop l) * (root s * drop l)ᵀ) = tail l (fun i ↦ s i ^ 2) := by
  rw [root, drop, diagonal_mul_diagonal, diagonal_transpose, diagonal_mul_diagonal, diag_sq,
    tail, show Ici l = univ.filter (fun i ↦ l ≤ i) by ext; simp, sum_filter]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases h : l ≤ i <;> simp [h, Real.mul_self_sqrt (hn i)]

variable {Q K : Mat d} {s : Fin d → ℝ}

theorem balanced (hQ : IsUnit Q.det) (hK : IsUnit K.det) (hn : ∀ i, 0 ≤ s i)
    (hs : Q*K = diagonal s) :
    ∃ L R : Mat d, L * Rᵀ = 1 ∧ Q*L = root s ∧ Kᵀ*R = root s := by
  refine ⟨Q⁻¹ * root s, (K⁻¹)ᵀ * root s, ?_, ?_, ?_⟩
  · rw [transpose_mul, transpose_transpose, ← Matrix.mul_assoc, Matrix.mul_assoc Q⁻¹,
      square hn, ← hs, ← Matrix.mul_assoc, nonsing_inv_mul _ hQ, one_mul, mul_nonsing_inv _ hK]
  · rw [← Matrix.mul_assoc, mul_nonsing_inv _ hQ, one_mul]
  · rw [← Matrix.mul_assoc, ← transpose_mul, nonsing_inv_mul _ hK, transpose_one, one_mul]

theorem feasible {L R : Mat d} (h : L * Rᵀ = 1) (l : Fin d) :
    (L * keep l * Rᵀ).rank ≤ l.val ∧
    1 - L * keep l * Rᵀ = (L * drop l) * (R * drop l)ᵀ := by
  refine ⟨(rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans_eq (keep_rank l)), ?_⟩
  rw [sub_eq_iff_eq_add', transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc L (drop l),
      ← Matrix.add_mul, ← Matrix.mul_add, split, mul_one, h]

theorem separated (Q K A : Mat d) {B C : Matrix (Fin d) J ℝ} (h : 1-A = B * Cᵀ) :
    Q * (1-A) * K = (Q * B) * (Kᵀ * C)ᵀ := by
  rw [h, transpose_mul, transpose_transpose, Matrix.mul_assoc,
      Matrix.mul_assoc, Matrix.mul_assoc]

theorem minimum_score (hs : Q*K = diagonal s) (h : Antitone s) (hn : ∀ i, 0 ≤ s i)
    (l : Fin d) (A : Mat d) (ha : A.rank ≤ l.val) :
    √(tail l (fun i ↦ s i ^ 2)) ≤ score Q K A := by
  rw [score, Matrix.mul_sub, mul_one, Matrix.sub_mul, hs]
  exact sqrt_le_sqrt (score_lower l h hn _
    ((rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ha)))

theorem minimum_factor (hs : Q*K = diagonal s) (h : Antitone s) (hn : ∀ i, 0 ≤ s i)
    (l : Fin d) (A : Mat d) (ha : A.rank ≤ l.val)
    (B C : Matrix (Fin d) J ℝ) (he : 1-A = B*Cᵀ) : tail l s ≤ factor Q K B C := by
  have hh := separated Q K A he
  rw [Matrix.mul_sub, mul_one, Matrix.sub_mul, hs] at hh
  have hlo := factor_lower l h hn _ ((rank_mul_le_left _ _).trans
    ((rank_mul_le_right _ _).trans ha)) _ _ hh
  exact (le_abs_self _).trans ((sqrt_sq_eq_abs _).symm.le.trans (sqrt_le_sqrt hlo))

/-- One pair of balanced frames yields admissible optimizers simultaneously for
every cutoff. The reverse inequalities hold for all factorizations above. -/
theorem simultaneous (hQ : IsUnit Q.det) (hK : IsUnit K.det) (hn : ∀ i, 0 ≤ s i)
    (hs : Q*K = diagonal s) :
    ∃ L R : Mat d, L * Rᵀ = 1 ∧
      Lᵀ * (Qᵀ * Q) * L = diagonal s ∧ Rᵀ * (K * Kᵀ) * R = diagonal s ∧
      ∀ l : Fin d, let A := L * keep l * Rᵀ
                   let B := L * drop l
                   let C := R * drop l
                   A.rank ≤ l.val ∧ 1-A = B*Cᵀ ∧ factor Q K B C = tail l s ∧
                   score Q K A = √(tail l (fun i ↦ s i ^ 2)) := by
  obtain ⟨L,R,h0,hL,hR⟩ := balanced hQ hK hn hs
  have hr : (root s)ᵀ * root s = diagonal s := by
    simpa only [root, diagonal_transpose] using square hn
  refine ⟨L,R,h0,?_,?_,?_⟩
  · rw [← Matrix.mul_assoc Lᵀ, ← transpose_mul, Matrix.mul_assoc, hL, hr]
  · rw [← Matrix.mul_assoc Rᵀ, show Rᵀ * K = (Kᵀ * R)ᵀ by
          rw [transpose_mul, transpose_transpose], Matrix.mul_assoc, hR, hr]
  intro l
  obtain ⟨ha,he⟩ := feasible h0 l
  refine ⟨ha,he,?_,?_⟩
  · have ht : 0 ≤ tail l s := sum_nonneg fun i _ ↦ hn i
    rw [factor, ← Matrix.mul_assoc Q, ← Matrix.mul_assoc Kᵀ, hL, hR, tail_norm hn,
      ← sq, sqrt_sq ht]
  · rw [score, separated _ _ _ he, ← Matrix.mul_assoc Q, ← Matrix.mul_assoc Kᵀ, hL, hR,
        product_norm hn]

end CertifiedAttention.Gauge
