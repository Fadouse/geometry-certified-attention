module

public import CertifiedAttention.Isotropic

/-! # Attainment by the 2d signed coordinate vectors -/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Symmetric
open Finset Real Recovery

variable {d : ℕ} (ρ t : ℝ) (a : Fin d)

def axis (z : Fin d × Bool) (i : Fin d) : ℝ :=
  if i = z.1 then (if z.2 then ρ else -ρ) else 0

def axial (i : Fin d) : ℝ := if i = a then t else 0

def opposite (d : ℕ) : Fin d × Bool ≃ Fin d × Bool where
  toFun z := (z.1,!z.2)
  invFun z := (z.1,!z.2)
  left_inv := by rintro ⟨i,_|_⟩ <;> rfl
  right_inv := by rintro ⟨i,_|_⟩ <;> rfl

theorem reflected (z : Fin d × Bool) (i : Fin d) :
    axis ρ z i + axis ρ (opposite d z) i = 2*(0:ℝ) := by
  rcases z with ⟨j,b⟩
  cases b <;> by_cases h : i = j <;> simp [axis,opposite,h]

theorem radius_axis (z : Fin d × Bool) : ∑ j, axis ρ z j ^ 2 = ρ^2 := by
  rcases z with ⟨i,b⟩
  cases b <;> simp [axis, ite_pow]

theorem norm_axial : ∑ i, axial t a i ^ 2 = t^2 := by simp [axial, ite_pow]

theorem isotropic_axis : Isotropic (axis (d := d) ρ) ρ := by
  intro i j
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, axis, ite_true, Bool.false_eq_true, ite_false]
  rw [sum_eq_single i]
  · by_cases hij : i = j
    · subst j
      simp
      ring
    · simp [hij,Ne.symm hij]
  · intro l _ hl
    simp [Ne.symm hl]
  · simp

theorem axial_score (z : Fin d × Bool) :
    score (axis ρ) (axial t a) z = t * axis ρ z a := by
  simp [score, axial]

theorem axis_median (hd : 2 ≤ d) : Median (score (axis ρ) (axial t a)) 0 := by
  have hneg (y : ℝ) : ¬|y| < 0 := not_lt.mpr (abs_nonneg _)
  refine ⟨le_rfl, by simp [hneg], ?_⟩
  have h : univ.filter (fun z ↦ 0 < |score (axis ρ) (axial t a) z|) ⊆
      ({a} : Finset (Fin d)) ×ˢ (univ : Finset Bool) := by
    rintro ⟨i,b⟩ hi
    have hp := (mem_filter.mp hi).2
    by_cases he : a = i
    · simp [he]
    · simp [axial_score, axis, he] at hp
  have hh := Nat.mul_le_mul_left 2 (card_le_card h)
  exact hh.trans (by simp; omega)

theorem axis_risk : risk (score (axis ρ) (axial t a)) 0 = axisBound d (ρ*t) := by
  let x := score (axis ρ) (axial t a)
  have h (z : Fin d × Bool) :
      cosh (x z) - 1 = if a = z.1 then cosh (ρ*t)-1 else 0 := by
    rcases z with ⟨i,b⟩
    cases b <;> by_cases hi : a = i <;> simp [x, axial_score, axis, hi, mul_comm t]
  have he : ∑ i, (cosh (x i)-1) = 2*(cosh (ρ*t)-1) := by
    simp only [h, Fintype.sum_prod_type, Fintype.sum_bool, sum_add_distrib]
    simp [two_mul]
  have hm : ∑ i, cosh (x i) = 2*((d:ℝ) + cosh (ρ*t) - 1) := by
    simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat, mul_one] at he
    linarith
  change risk x 0 = _
  rw [risk, deviation, cosh_zero, hm, axisBound]
  simp only [abs_of_nonneg (sub_nonneg.mpr (one_le_cosh _)), he]
  exact mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)

theorem axis_attains {E S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hd : 2 ≤ d) (side : (Fin d × Bool → E) → S) (even : ∀ v, side (-v) = side v)
    {M : ℝ} (hM : 0 ≤ M) (e : E) (he : ‖e‖ = 1) :
    IsLeast (risks (features (axis ρ)) (prob (score (axis ρ) (axial t a))) side M)
      (M * axisBound d (ρ*t)) := by
  let : NeZero d := ⟨by omega⟩
  have hm := axis_median ρ t a hd
  have hh := key_minimax (opposite d) (axis ρ) (axial t a) (fun _ ↦ 0)
    (reflected ρ) side even hM e he (m := 0) (by simpa using hm)
  simpa [axis_risk] using hh

end CertifiedAttention.Symmetric
