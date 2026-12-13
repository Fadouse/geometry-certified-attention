module

public import CertifiedAttention.Canonical
public import CertifiedAttention.Signs
public import CertifiedAttention.Lattice

/-!
# Simultaneous optimality of the ball on cubic cells

The input support contains every corner and lies in their box. Apply
the nuclear floor to the uniform corner law. Isotropic mean squared
width and worst squared width are minimized by the same ball.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Cube
open Finset Matrix Real Gauge Hidden
open scoped Matrix MatrixOrder

variable {d : ℕ} {h : ℝ}

def corner (h : ℝ) (w : Bits d) (i : Fin d) := h * digit (w i)
def prob (_ : Bits d) : ℝ := (Fintype.card (Bits d) : ℝ)⁻¹
def scalar (d : ℕ) (h : ℝ) : Mat d := diagonal fun _ ↦ h

theorem centered (h : ℝ) : ∑ w : Bits d, prob w • corner h w = 0 := by
  funext i
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,prob,corner,smul_eq_mul,
    ← mul_sum,Signs.zero,mul_zero]

theorem unit : ∑ w : Bits d, prob w = 1 := by
  simp only [prob,sum_const,card_univ,nsmul_eq_mul]
  exact mul_inv_cancel₀ (by positivity)

theorem corners (d : ℕ) (h : ℝ) : scalar d h * (scalar d h)ᵀ =
    ∑ w : Bits d, prob w • vecMulVec (corner h w) (corner h w) := by
  rw [scalar,diagonal_transpose,diagonal_mul_diagonal]
  ext i j
  simp only [diagonal_apply,Matrix.sum_apply,Matrix.smul_apply,vecMulVec_apply,
    smul_eq_mul,corner, mul_mul_mul_comm h _ h]
  by_cases hij : i = j
  · subst j
    simp only [ite_true,Signs.square,mul_one,← sum_mul,unit,one_mul]
  · simp only [ite_eq_right hij,prob,← mul_sum,Signs.orthogonal i j hij,mul_zero]

def covers (A : Set (Fin d → ℝ)) (M : Mat d) :=
  M.PosDef ∧ ∃ c, ∀ x ∈ A, (x+c) ⬝ᵥ (M⁻¹ *ᵥ (x+c)) ≤ 1

theorem floor {A : Set (Fin d → ℝ)} {M : Mat d}
    (hh : 0 ≤ h) (support : ∀ w, corner h w ∈ A) (hM : covers A M) :
    (d:ℝ) * (d * h^2) ≤ M.trace := by
  obtain ⟨hm,c,hc⟩ := hM
  obtain ⟨R,T,hrt,hR,hT⟩ := Canonical.shape hm
  have H := ellipsoid_floor 1 R T (scalar d h) 1 1 (fun _ ↦ h) (corner h) prob (T *ᵥ c)
    hrt (by simp) (by simp) (by simp [scalar]) (fun _ ↦ by unfold prob; positivity)
    unit (centered h) (corners d h)
    (fun i ↦ by rw [← mulVec_add,Canonical.quadratic,hT];exact hc _ (support i))
  have ht : 0 ≤ M.trace := by
    have := frobSq_nonneg Rᵀ
    rwa [frobSq,transpose_transpose,hR] at this
  simp only [transpose_one,one_mul,hR,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at H
  have hsq := pow_le_pow_left₀ (by positivity) H 2
  rw [Real.sq_sqrt ht] at hsq
  nlinarith

theorem form (u : ℝ) (q : Fin d → ℝ) :
    q ⬝ᵥ (scalar d u *ᵥ q) = u * ∑ i, q i ^ 2 := by
  simp [scalar,dotProduct,mulVec_diagonal,mul_sum, sq, mul_left_comm]

variable [NeZero d]

theorem ball {A : Set (Fin d → ℝ)} (hh : 0 < h)
    (box : ∀ x ∈ A, ∀ j, |x j| ≤ h) : covers A (scalar d (d*h^2)) := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hp : 0 < d*h^2 := by positivity
  refine ⟨Matrix.PosDef.diagonal (by intro i; exact hp),0,fun x hx ↦ ?_⟩
  have hi : scalar d (d*h^2) * scalar d (d*h^2)⁻¹ = 1 := by
    simp only [scalar,diagonal_mul_diagonal,mul_inv_cancel₀ hp.ne',diagonal_one]
  rw [add_zero, Matrix.inv_eq_right_inv hi,form,inv_mul_le_iff₀ hp,mul_one]
  simpa only [sq_abs,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s:=univ) (fun j _ ↦ pow_le_pow_left₀ (abs_nonneg _) (box x hx j) 2)


def worst (A : Set (Fin d → ℝ)) := {z : ℝ | ∃ M : Mat d, covers A M ∧
    ∀ q : Fin d → ℝ, ∑ i, q i ^ 2 = 1 → q ⬝ᵥ (M *ᵥ q) ≤ z}

def average (A : Set (Fin d → ℝ)) := {z : ℝ | ∃ M : Mat d, covers A M ∧ M.trace/d = z}

theorem average_le_worst (M : Mat d) {z : ℝ}
    (hs : ∀ q : Fin d → ℝ, ∑ i, q i ^ 2 = 1 → q ⬝ᵥ (M *ᵥ q) ≤ z) : M.trace/d ≤ z := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have h (j : Fin d) : M j j ≤ z := by
    simpa [Pi.single_apply,mulVec,dotProduct] using hs (Pi.single j 1) (by simp [Pi.single_apply])
  rw [div_le_iff₀ hd,mul_comm]
  simpa [trace] using sum_le_sum (s:=univ) (fun j _ ↦ h j)

theorem simultaneous {A : Set (Fin d → ℝ)} (hh : 0 < h)
    (support : ∀ w, corner h w ∈ A) (box : ∀ x ∈ A, ∀ j, |x j| ≤ h) :
    IsLeast (average A) (d*h^2) ∧ IsLeast (worst A) (d*h^2) := by
  have hb := ball hh box
  have hd : 0 < (d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hl (M : Mat d) (hm : covers A M) : d*h^2 ≤ M.trace/d := by
    rw [le_div_iff₀ hd,mul_comm]
    exact floor hh.le support hm
  constructor
  · refine ⟨⟨_,hb,?_⟩,?_⟩
    · simp [scalar,trace_diagonal]; field_simp
    · rintro _ ⟨M,hm,rfl⟩; exact hl M hm
  · refine ⟨⟨_,hb,fun q hq ↦ by rw [form,hq,mul_one]⟩,?_⟩
    rintro z ⟨M,hm,hs⟩
    exact (hl M hm).trans (average_le_worst M hs)

def cell (d a : ℕ) (δ : ℝ) := Set.range (fun i : Fin d → Fin a ↦ fun j ↦ δ * Grid.coord (i j))

theorem lattice (d a : ℕ) [NeZero d] (ha : 2 ≤ a) {δ : ℝ} (hd : 0 < δ) :
    IsLeast (average (cell d a δ)) (d*(δ*(a-1))^2) ∧
    IsLeast (worst (cell d a δ)) (d*(δ*(a-1))^2) := by
  have h : 1 < (a:ℝ) := by exact_mod_cast ha
  apply simultaneous (mul_pos hd (sub_pos.mpr h))
  · intro w
    let i : Fin a := ⟨0,by omega⟩
    refine ⟨fun j ↦ if w j then i.rev else i, ?_⟩
    funext j
    cases hj : w j <;> simp [corner,digit,hj,Grid.coord_rev]
    all_goals simp [Grid.coord,i]; ring
  · rintro _ ⟨i,rfl⟩ j
    dsimp only
    rw [abs_mul,abs_of_pos hd]
    apply mul_le_mul_of_nonneg_left _ hd.le
    have hij : ((i j).val:ℝ)+1 ≤ a := by exact_mod_cast (i j).isLt
    rw [Grid.coord,abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (i j).val]

omit [NeZero d] in
/-- The squared score radius of the optimal ball, relative to the
directional variance of the uniform grid. The score coefficients in
`q` include the scale of the lattice spacing. -/
theorem variance_ratio (a : ℕ) [NeZero a] (ha : 2 ≤ a)
    (q : Fin d → ℝ) (hq : 0 < ∑ j, q j ^ 2) :
    (d * ((a:ℝ)-1)^2 * ∑ j, q j^2) / (Node.rms (Grid.score (a:=a) q))^2 =
      3 * d * ((a:ℝ)-1) / ((a:ℝ)+1) := by
  have h : 1 < (a:ℝ) := by exact_mod_cast ha
  have hp := sub_pos.mpr h
  rw [Node.rms_sq, Grid.score_variance, show (a:ℝ)^2-1 = (a-1:ℝ)*(a+1) by ring]
  field_simp

end CertifiedAttention.Cube
