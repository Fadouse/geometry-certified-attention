module

public import CertifiedAttention.Signs
public import CertifiedAttention.Adaptive
public import CertifiedAttention.Grid

/-!
# Fresh signs on unvisited cells

Exchange the unobserved coordinates of two independent sign vectors.
The set of visited coordinates depends on the first run, so preservation
of the transcript is needed for this exchange to be an involution.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Random
open Finset Real Adaptive Hidden Node

def miss (ε z : ℝ) : ℝ := if ε < z then 1 else 0

theorem miss_mono (ε : ℝ) {x y : ℝ} (h : x ≤ y) : miss ε x ≤ miss ε y := by
  unfold miss
  split_ifs <;> norm_num
  linarith

theorem miss_nonneg (ε z : ℝ) : 0 ≤ miss ε z := by unfold miss; split <;> simp

variable {C Q A E : Type*} [Fintype C] [DecidableEq C]

theorem small_ball (a : C → ℝ) (b : ℝ) (s : Finset C) {ε : ℝ} (he : 0 < ε)
    (h : 4*ε^2 ≤ ∑ i ∈ s, a i ^ 2) :
    3/16 ≤ avg (fun w ↦ miss ε |Signs.signed a b s w|) := by
  let T := b^2 + ∑ i ∈ s, a i ^ 2
  have ht : 4*ε^2 ≤ T := by unfold T; linarith [sq_nonneg b]
  have hp : 0 < T := by nlinarith
  have bound (z : ℝ) : (8*T) * z^2 ≤ (16*T^2) * miss ε |z| + z^4 + (8*T)*ε^2 := by
    unfold miss
    split
    next _ => nlinarith only [sq_nonneg (z^2-4*T),mul_nonneg hp.le (sq_nonneg ε)]
    next hz =>
      have hh := sq_le_sq.mpr ((not_lt.mp hz).trans (le_abs_self _))
      nlinarith only [mul_le_mul_of_nonneg_left hh hp.le,sq_nonneg (z^2)]
  have hh := avg_mono (fun w ↦ bound (Signs.signed a b s w))
  obtain ⟨h₂,h₄⟩ := Signs.moments a b s
  rw [avg_mul,avg_add,avg_add,avg_mul,avg_const,h₂] at hh
  apply le_of_mul_le_mul_left _ (show 0 < 16*T^2 by positivity)
  change avg _ ≤ 3*T^2 at h₄
  change 8*T*T ≤ _ at hh
  nlinarith only [h₄,hh,mul_le_mul_of_nonneg_left ht hp.le]

abbrev Input (C : Type*) := C → Bool

def replace (U : Finset C) (w v : Input C) (i : C) := if i ∈ U then w i else v i

omit [Fintype C] in
theorem recover (U : Finset C) (w v : Input C) :
    replace U (replace U w v) (replace U v w) = w := by
  ext i
  by_cases hi : i ∈ U <;> simp [replace,hi]

variable (o : Input C → Q → A) (mark : Q → C) (D : Strategy Q A E)

def touched (w : Input C) := ((queries (o w) D).map mark).toFinset

omit [Fintype C] in
theorem size (w : Input C) : (touched o mark D w).card ≤ cost (o w) D :=
  (List.toFinset_card_le _).trans_eq (List.length_map ..)

variable (hl : Local o mark)
include hl in
omit [Fintype C] in
theorem stable (w v : Input C) :
    let w' := replace (touched o mark D w) w v
    touched o mark D w' = touched o mark D w ∧ run (o w') D = run (o w) D := by
  have h (q : Q) (hq : q ∈ queries (o w) D) :
      o w q = o (replace (touched o mark D w) w v) q := by
    apply hl
    have ha : mark q ∈ touched o mark D w :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨q,hq,rfl⟩)
    simp [replace,ha]
  obtain ⟨h₁,h₂⟩ := transcript D h
  exact ⟨congrArg (fun z : List Q ↦ (z.map mark).toFinset) h₁.symm,h₂.symm⟩

def swap (z : Input C × Input C) :=
  let U := touched o mark D z.1
  (replace U z.1 z.2,replace U z.2 z.1)

include hl in
omit [Fintype C] in
theorem involution : Function.Involutive (swap o mark D) := by
  rintro ⟨w,v⟩
  simp only [swap,(stable o mark D hl w v).1,recover]

include hl in
theorem resample (f : Input C → ℝ) :
    avg f = avg (fun w ↦ avg (fun v ↦ f (replace (touched o mark D w) w v))) := by
  let e : Input C × Input C ≃ Input C × Input C :=
    ⟨swap o mark D,swap o mark D,involution o mark D hl,involution o mark D hl⟩
  have h := Grid.avg_equiv e (fun p ↦ f p.1)
  rw [Grid.avg_product,Grid.avg_product (fun p : Input C × Input C ↦ f p.1)] at h
  simp only [avg_const] at h
  exact h.symm

end CertifiedAttention.Random
