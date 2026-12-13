module

public import CertifiedAttention.Minimax
public import CertifiedAttention.Symmetric

/-!
# Median certificates with ties

Balance the two extreme assignments of signs at ties by interpolation.
The resulting witness is a function of the absolute score alone.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Symmetric
open Finset Real Recovery

variable {T : Type*} [Fintype T]

def Median (x : T → ℝ) (m : ℝ) :=
  0 ≤ m ∧ 2 * #{i | |x i| < m} ≤ Fintype.card T ∧
    2 * #{i | m < |x i|} ≤ Fintype.card T

theorem exists_median [Nonempty T] (x : T → ℝ) : ∃ m, Median x m := by
  classical
  let A := univ.filter (fun i ↦ 2 * #{j | |x i| < |x j|} ≤ Fintype.card T)
  have hn : A.Nonempty := by
    obtain ⟨i,hi,hm⟩ := exists_max_image univ (fun i ↦ |x i|) univ_nonempty
    have h : univ.filter (fun j ↦ |x i| < |x j|) = ∅ :=
      filter_eq_empty_iff.mpr fun j hj ↦ not_lt.mpr (hm j hj)
    exact ⟨i,mem_filter.mpr ⟨hi,by simp [h]⟩⟩
  obtain ⟨i,hi,hm⟩ := exists_min_image A (fun i ↦ |x i|) hn
  refine ⟨|x i|,abs_nonneg _,?_,(mem_filter.mp hi).2⟩
  by_contra! h
  let B := univ.filter fun j ↦ |x j| < |x i|
  have hb : 0 < B.card := by unfold B; omega
  obtain ⟨j,hj,hh⟩ := exists_max_image B (fun j ↦ |x j|) (card_pos.mp hb)
  have hcard : #{k | |x j| < |x k|} + B.card ≤ Fintype.card T := by
    rw [← card_union_of_disjoint (show Disjoint (univ.filter fun k ↦ |x j| < |x k|) B from
      disjoint_left.mpr fun k hk hk' ↦ not_lt.mpr (hh k hk') (mem_filter.mp hk).2)]
    exact card_le_univ _
  have ha : j ∈ A := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    unfold B at hcard
    omega
  exact not_lt.mpr (hm j ha) (mem_filter.mp hj).2

theorem interpolate {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (1-t)*a+t*b = 0 := by
  rcases ha.eq_or_lt with h|h
  · exact ⟨0,le_rfl,zero_le_one,by simp [h]⟩
  have hp : 0 < b-a := by linarith
  refine ⟨-a/(b-a), div_nonneg (by linarith) hp.le, (div_le_iff₀ hp).mpr (by linarith), ?_⟩
  field_simp
  ring

theorem count_sign (p : T → Prop) [DecidablePred p] :
    (∑ i, if p i then (1:ℝ) else -1) = 2 * (#{i | p i} : ℝ) - Fintype.card T := by
  have h (i : T) : (if p i then (1:ℝ) else -1) = 2*(if p i then 1 else 0)-1 := by
    split <;> norm_num
  simp only [h, sum_sub_distrib, ← mul_sum, ← sum_filter, sum_const, card_univ,
    nsmul_eq_mul, mul_one]

theorem witness (x : T → ℝ) {m : ℝ} (hm : Median x m) :
    ∃ w : ℝ → ℝ, (∀ a, |w a| ≤ 1) ∧ (∑ i, w |x i|) = 0 ∧
    ∀ i, w |x i| * (cosh (x i) - cosh m) = |cosh (x i) - cosh m| := by
  let low (a : ℝ) : ℝ := if m < a then 1 else -1
  let high (a : ℝ) : ℝ := -(if a < m then 1 else -1)
  have hl : ∑ i, low |x i| ≤ 0 := by
    unfold low
    rw [count_sign (fun i ↦ m < |x i|), sub_nonpos]
    exact_mod_cast hm.2.2
  have hh : 0 ≤ ∑ i, high |x i| := by
    unfold high
    rw [sum_neg_distrib, neg_nonneg, count_sign (fun i ↦ |x i| < m), sub_nonpos]
    exact_mod_cast hm.2.1
  obtain ⟨t,ht,ht',he⟩ := interpolate hl hh
  refine ⟨fun a ↦ (1-t)*low a + t*high a, ?_, ?_, ?_⟩
  · intro a
    dsimp only [low, high]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum, he]
  · intro i
    have hm' := abs_of_nonneg hm.1
    rcases lt_trichotomy |x i| m with h|h|h
    · have hc := cosh_le_cosh.mpr (show |x i| ≤ |m| by rw [hm']; exact h.le)
      rw [abs_of_nonpos (sub_nonpos.mpr hc)]
      simp only [low,high,ite_eq_left h,ite_eq_right (not_lt.mpr h.le)]
      ring
    · have heq : cosh (x i) = cosh m := by rw [← cosh_abs, h]
      simp [heq]
    · have hc := cosh_le_cosh.mpr (show |m| ≤ |x i| by rw [hm']; exact h.le)
      rw [abs_of_nonneg (sub_nonneg.mpr hc)]
      simp only [low,high,ite_eq_left h,ite_eq_right (not_lt.mpr h.le)]
      ring

end CertifiedAttention.Symmetric
