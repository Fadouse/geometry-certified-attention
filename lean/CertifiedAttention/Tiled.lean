module

public import CertifiedAttention.Examples

/-!
# Exact fixed-query error across the entire lattice

The normalized local probability vector is the same in every leaf.
Primal and dual optimizers can therefore be combined with the leaf masses
to give matching programs on the disjoint union of all leaves.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Tiled
open Finset Real Recovery CertifiedAttention.Symmetric
open CertifiedAttention.Lattice

variable {C D J E S : Type*} [Fintype C] [DecidableEq C] [Fintype D] [Fintype J]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def columns (F : C → D → J → ℝ) (a : C × D) (t : C × J) :=
  if a.1 = t.1 then F a.1 a.2 t.2 else 0

def scores (b : C → ℝ) (x : J → ℝ) (t : C × J) := b t.1 + x t.2

omit [DecidableEq C] in
theorem factor (b : C → ℝ) (x : J → ℝ) (i : C) (j : J) :
    prob (scores b x) (i,j) = prob b i * prob x j := by
  simp only [prob,mass,scores,Fintype.sum_prod_type,exp_add,← mul_sum,← sum_mul,
    div_mul_div_comm]

omit [Fintype J] in
theorem fit_columns (F : C → D → J → ℝ) (b : C → ℝ) (a : C → D → ℝ) (i : C) (j : J) :
    fit (columns F) (fun t ↦ prob b t.1 * a t.1 t.2) (i,j) = prob b i * fit (F i) (a i) j := by
  rw [fit,Fintype.sum_prod_type,sum_eq_single i]
  · simp [fit,columns,mul_sum,mul_assoc]
  · intro l _ h
    simp [columns,h]
  · simp

theorem combine [Nonempty C] (F : C → D → J → ℝ) (b : C → ℝ) (x : J → ℝ)
    (side : (C × J → E) → S) (even : ∀ v, side (-v) = side v)
    {M c : ℝ} (hm : 0 ≤ M) (e : E) (he : ‖e‖ = 1)
    (h : ∀ i, ∃ a w, feasible (F i) w ∧ loss (prob x) (fit (F i) a) = c ∧ gain (prob x) w = c) :
    IsLeast (risks (columns F) (prob (scores b x)) side M) (M*c) := by
  choose a w hw hl hg using h
  let A := fun t : C × D ↦ prob b t.1 * a t.1 t.2
  let W := fun t : C × J ↦ w t.1 t.2
  have hp : 0 < mass b := sum_pos (fun _ _ ↦ exp_pos _) univ_nonempty
  have hb : (∑ i, prob b i) = 1 := by
    simp only [prob,← sum_div]
    exact div_self hp.ne'
  have hf : feasible (columns F) W := by
    refine ⟨fun t ↦ (hw t.1).1 t.2, ?_⟩
    rintro ⟨i,d⟩
    rw [gain,Fintype.sum_prod_type,sum_eq_single i]
    · simp only [columns,ite_true,W]
      exact (hw i).2 d
    · intro l _ h
      simp [columns,Ne.symm h]
    · simp
  have hgain : gain (prob (scores b x)) W = c := by
    rw [gain,Fintype.sum_prod_type]
    have hhi (i : C) : ∑ j, prob (scores b x) (i,j) * W (i,j) = prob b i * c := by
      simp only [factor,W,mul_assoc,← mul_sum]
      exact congrArg (prob b i * ·) (hg i)
    simp only [hhi,← sum_mul,hb,one_mul]
  have hloss : loss (prob (scores b x)) (fit (columns F) A) = c := by
    rw [loss,Fintype.sum_prod_type]
    have hhi (i : C) :
        ∑ j, |prob (scores b x) (i,j) - fit (columns F) A (i,j)| = prob b i * c := by
      have hn : 0 ≤ prob b i := div_nonneg (exp_pos _).le hp.le
      simp only [factor,A,fit_columns,← mul_sub,abs_mul,abs_of_nonneg hn,← mul_sum]
      exact congrArg (prob b i * ·) (hl i)
    simp only [hhi,← sum_mul,hb,one_mul]
  have hh := matching _ _ side hm e he even A W hf (hloss.trans hgain.symm)
  rwa [hloss] at hh

variable {o m d a : ℕ} [NeZero o] {R M β t : ℝ}

open ProductGrid in
/-- Translation of a common leaf grid makes the exact error independent
of leaf location for every query, including non-diagonal directions. -/
theorem grid_minimax [NeZero a] (R : ℝ) (q : Fin d → ℝ) (hM : 0 ≤ M) (e : E) (he : ‖e‖ = 1)
    (side : (Rows d o × Rows d a → E) → S) (even : ∀ v, side (-v) = side v)
    (ht : Median (T:=Rows d a) (Grid.score (weights R q o a)) t) :
    IsLeast (risks (columns (fun i ↦ features (keys R i)))
      (prob (fun z ↦ logits R q z.1 z.2)) side M)
      (M * risk (T:=Rows d a) (Grid.score (weights R q o a)) t) := by
  let b := fun i : Rows d o ↦ score (key R) q i
  let x := Grid.score (a:=a) (weights R q o a)
  have hall : (fun z : Rows d o × Rows d a ↦ logits R q z.1 z.2) = scores b x :=
    funext fun z ↦ ProductGrid.split R q z.1 z.2
  rw [hall]
  apply combine _ _ _ side even hM e he
  intro i
  let k := keys (a:=a) R i
  have hs (y : Rows d a) (j : Fin d) :
      k y j + k (Grid.flip _ _ y) j = 2 * key R i j := by
    simp only [k,keys,key,layer_apply,mid_pair]
    have hy : mid (Grid.flip _ _ y j) = -mid (y j) := by
      change mid (y j).rev = _
      rw [mid,Grid.coord_rev,neg_div,mid]
    rw [hy]; ring
  have hc : (fun y ↦ score k q y - ∑ j, q j * key R i j) = x := by
    funext y
    change logits R q i y - b i = _
    rw [ProductGrid.split]
    exact add_sub_cancel_left _ _
  have hprob : prob (score k q) = prob x := by
    rw [show score k q = (fun j ↦ b i + x j) from funext (ProductGrid.split R q i),shift]
  have hh := key_minimax _ k q (key R i) hs (fun _ : Rows d a → ℝ ↦ ())
    (by simp) (M:=1) zero_le_one 1 (by simp) (m:=t) (by rwa [hc])
  rw [hc,hprob,one_mul] at hh
  obtain ⟨l,w,hw,heq,_,_⟩ := duality (features k) (prob x)
  have h' := matching (features k) (prob x) (fun _ : Rows d a → ℝ ↦ ())
    (M:=1) zero_le_one 1 (by simp) (by simp) l w hw heq
  rw [one_mul] at h'
  exact ⟨l,w,hw,h'.unique hh,heq.symm.trans (h'.unique hh)⟩

open ProductGrid in
theorem diagonal_minimax [NeZero m] (hr : 0 < R) (hM : 0 ≤ M) (e : E) (he : ‖e‖ = 1)
    (side : (Rows (d+2) o × Rows (d+2) (2*m) → E) → S)
    (even : ∀ v, side (-v) = side v)
    (ht : Median (T:=Rows (d+2) (2*m)) (Quartet.score (β/o)) t) :
    IsLeast (risks (columns (fun i ↦ features (keys R i)))
      (prob (fun z ↦ logits R (Quartet.diagonal d β R) z.1 z.2)) side M)
      (M * risk (T:=Rows (d+2) (2*m)) (Quartet.score (β/o)) t) := by
  have hx : Grid.score (a:=2*m) (weights R (Quartet.diagonal d β R) o (2*m)) =
      Quartet.score (d:=d) (β/o) := by
    funext i
    simp [Grid.score,weights,Quartet.diagonal,Fin.sum_univ_succ,Quartet.score,mid]
    field_simp
  rw [← hx] at ht ⊢
  exact grid_minimax R _ hM e he side even ht

end CertifiedAttention.Tiled
