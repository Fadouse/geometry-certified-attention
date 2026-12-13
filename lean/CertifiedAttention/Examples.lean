module

public import CertifiedAttention.Diagonal

/-!
# Finite examples in Sections 3 and 5

The diagonal comparisons hold at every positive score scale in dimension
at least two. Only the order of the finitely many scores is enumerated.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Quartet
open Finset Real Hidden CertifiedAttention.Lattice
open CertifiedAttention.Symmetric (Median risk deviation)

variable {d m : ℕ} {u b : ℝ}

theorem four_order (i j : Fin (2*2)) :
    (digit (bit i)*digit (bit j) = 1 ∧ 1/2 ≤ |mid i + mid j|) ∨
    (digit (bit i)*digit (bit j) = -1 ∧ |mid i + mid j| ≤ 1/2) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [digit,bit,finTwoEquiv,mid,Grid.coord,Fin.divNat]

theorem four_sign (u : ℝ) (x : Rows (d+2) (2*2)) :
    signs x * (cosh (score u x) - cosh (u/√2*(1/2))) =
      |cosh (score u x) - cosh (u/√2*(1/2))| := by
  rcases four_order (x 0) (x 1) with ⟨hs,ha⟩ | ⟨hs,ha⟩
  · have h : cosh (u/√2*(1/2)) ≤ cosh (score u x) := by
      rw [cosh_le_cosh,score,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
      exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
    rw [signs,hs,one_mul,abs_of_nonneg (sub_nonneg.mpr h)]
  · have h : cosh (score u x) ≤ cosh (u/√2*(1/2)) := by
      rw [cosh_le_cosh,score,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
      exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
    rw [signs,hs,neg_one_mul,abs_of_nonpos (sub_nonpos.mpr h)]

theorem four_exact (hb : Median (T:=Rows (d+2) (2*2)) (score u) b) :
    risk (T:=Rows (d+2) (2*2)) (score u) b = lower u := by
  refine le_antisymm ?_ (lower_risk _ _)
  have hp : 0 < ∑ i : Rows (d+2) (2*2), cosh (score u i) :=
    sum_pos (fun _ _ ↦ zero_lt_one.trans_le (one_le_cosh _)) univ_nonempty
  rw [risk,div_le_iff₀ hp,mul_comm (lower u)]
  refine (median_min _ hb (u/√2*(1/2))).trans_eq ?_
  rw [← signs_cosh u (u/√2*(1/2)),deviation]
  exact sum_congr rfl fun x _ ↦ (four_sign u x).symm

theorem overlap (d : ℕ) (hu : 0 < u) :
    ∃ p n : Rows (d+2) (2*4), signs p = 1 ∧ signs n = -1 ∧
      cosh (score u p) < cosh (score u n) := by
  let p : Rows (d+2) (2*4) := fun _ ↦ 4
  let n : Rows (d+2) (2*4) := Fin.cons 0 (fun _ ↦ 4)
  have h0 : bit (0 : Fin (2*4)) = false := by decide
  have h4 : bit (4 : Fin (2*4)) = true := by decide
  refine ⟨p,n,by simp [p,signs,h4,digit], by simp [n,signs,h4,h0,digit],?_⟩
  rw [cosh_lt_cosh,score,score,abs_mul,abs_mul]
  apply mul_lt_mul_of_pos_left _ (abs_pos.mpr (by positivity))
  norm_num [p,n,mid,Grid.coord]

theorem eight_strict (d : ℕ) (hu : 0 < u) (b : ℝ) :
    lower u < risk (T:=Rows (d+2) (2*4)) (score u) b := by
  have hp : 0 < ∑ i : Rows (d+2) (2*4), cosh (score u i) :=
    sum_pos (fun _ _ ↦ zero_lt_one.trans_le (one_le_cosh _)) univ_nonempty
  rw [risk,lt_div_iff₀ hp,mul_comm (lower u),← signs_cosh u b]
  apply sum_lt_sum
  · intro i _
    exact (le_abs_self _).trans_eq (by rw [abs_mul,signs_abs,one_mul])
  · obtain ⟨p,n,hp,hn,ho⟩ := overlap d hu
    rcases lt_or_ge (cosh (score u p)) (cosh b) with h|h
    · refine ⟨p,mem_univ _,?_⟩
      rw [hp,one_mul,abs_of_neg (sub_neg.mpr h)]
      linarith
    · refine ⟨n,mem_univ _,?_⟩
      rw [hn,neg_one_mul,abs_of_pos (sub_pos.mpr (h.trans_lt ho))]
      linarith

/-- The median objective is the true risk, even with extra even statistics. -/
theorem local_minimax [NeZero m] {E S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (side : (Rows (d+2) (2*m) → E) → S) (even : ∀ v, side (-v) = side v)
    {M : ℝ} (hm : 0 ≤ M) (e : E) (he : ‖e‖ = 1) (hb : Median (T:=Rows (d+2) (2*m)) (score u) b) :
    IsLeast (Recovery.risks (Symmetric.features (key 1))
      (Symmetric.prob (score u)) side M) (M * risk (T:=Rows (d+2) (2*m)) (score u) b) := by
  have h (x : Rows (d+2) (2*m)) (i : Fin (d+2)) :
      key 1 x i + key 1 (Grid.flip _ _ x) i = 2*(0:ℝ) := by
    change 1 * mid (x i) + 1 * mid (x i).rev = _
    simp [mid, Grid.coord_rev,neg_div]
  have hq : Symmetric.score (key 1) (diagonal (d:=d) u 1) =
      (score (g:=2*m) u) := funext (logits one_pos u)
  have hh := Symmetric.key_minimax (Grid.flip _ _) (key 1) (diagonal d u 1)
    (fun _ ↦ 0) h side even hm e he (m:=b) (by simpa [hq] using hb)
  simpa [hq] using hh

end CertifiedAttention.Quartet

namespace CertifiedAttention.Symmetric
open Finset Real Recovery

def triangle : Fin 3 → Fin 2 → ℝ := ![![-1,1],![0,0],![1,1]]

/-- The three affine features can fit any weights on this triangle. -/
theorem triangle_exact {E S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (side : (Fin 3 → E) → S) (even : ∀ v, side (-v) = side v)
    {M : ℝ} (hm : 0 ≤ M) (e : E) (he : ‖e‖ = 1) (p : Fin 3 → ℝ) :
    IsLeast (risks (features triangle) p side M) 0 := by
  let c := fun j : Option (Fin 2) ↦ j.elim (p 1) ![(p 2-p 0)/2,(p 0+p 2)/2-p 1]
  have h : fit (features triangle) c = p := by
    funext i
    fin_cases i <;> simp [c,triangle,fit,features,Fintype.sum_option,Fin.sum_univ_two] <;> ring
  have hz : feasible (features triangle) (fun _ ↦ 0) := by simp [feasible,gain]
  simpa [h,loss] using matching _ p side hm e he even c _ hz (by simp [h,loss,gain])

/-- The scores are symmetric, but substituting them into (10) gives
a strictly positive number despite exact recovery. -/
theorem triangle_scores :
    let x := score triangle ![1,0]
    x = ![-1,0,1] ∧ Median x 1 ∧ 0 < risk x 1 := by
  have h : score triangle ![1,0] = ![-1,0,1] := by
    funext i; fin_cases i <;> simp [score,triangle,Fin.sum_univ_two]
  rw [h]
  refine ⟨rfl,?_,?_⟩
  · have h₁ : (univ.filter fun i : Fin 3 ↦ |(![-1,0,1] : Fin 3 → ℝ) i| < 1) = {1} := by
      ext i; fin_cases i <;> norm_num
    have h₂ : (univ.filter fun i : Fin 3 ↦ 1 < |(![-1,0,1] : Fin 3 → ℝ) i|) = ∅ := by
      ext i; fin_cases i <;> norm_num
    norm_num [Median,h₁,h₂]
  · have hp : 1 < cosh 1 := by
      rw [← cosh_zero,cosh_lt_cosh]
      norm_num
    norm_num [risk,deviation,Fin.sum_univ_succ,cosh_neg]
    exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hp.ne)) (by linarith)

end CertifiedAttention.Symmetric
