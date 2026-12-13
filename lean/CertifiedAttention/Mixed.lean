module

public import CertifiedAttention.Minimax
public import CertifiedAttention.Adaptive

/-!
# Known keys: exact risk after buying moments and raw rows

A selected row adds a coordinate feature. Its free coefficient removes
that coordinate from the L1 objective. Nonlinear decoders and even side
observations are included. For raw rows alone the zero transcript proves
that adaptive selection cannot improve the best fixed subset.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Mixed
open Finset Real Recovery Adaptive

variable {T D E S : Type*} [Fintype T] [DecidableEq T] [Fintype D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {M ε : ℝ}

def addRows (F : D → T → ℝ) (U : Finset T) : D ⊕ T → T → ℝ :=
  Sum.elim F (fun j i ↦ if j=i then (if i ∈ U then 1 else 0) else 0)

def trimmed (F : D → T → ℝ) (p : T → ℝ) (U : Finset T) (a : D → ℝ) :=
  ∑ i ∈ univ \ U, |p i - fit F a i|

theorem fit_rows (F : D → T → ℝ) (U : Finset T) (a : D ⊕ T → ℝ) (i : T) :
    fit (addRows F U) a i =
      fit F (a ∘ Sum.inl) i + if i ∈ U then a (.inr i) else 0 := by
  simp [fit,Fintype.sum_sum_type,addRows,mul_ite]

theorem left (F : D → T → ℝ) (p : T → ℝ) (U : Finset T) (a : D ⊕ T → ℝ) :
    trimmed F p U (a ∘ Sum.inl) ≤ loss p (fit (addRows F U) a) := by
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ (univ \ U))
    (f:=fun i ↦ |p i - fit (addRows F U) a i|) (fun _ _ _ ↦ abs_nonneg _))
  exact sum_congr rfl fun i hi ↦ by rw [fit_rows,ite_eq_right (mem_sdiff.mp hi).2,add_zero]

theorem right (F : D → T → ℝ) (p : T → ℝ) (U : Finset T) (a : D → ℝ) :
    ∃ v, loss p (fit (addRows F U) v) = trimmed F p U a := by
  let v := Sum.elim a (fun j ↦ p j-fit F a j)
  refine ⟨v,?_⟩
  rw [loss,← sum_sdiff (subset_univ U)]
  have hv : v ∘ Sum.inl = a := rfl
  have hz : ∑ i ∈ U, |p i-fit (addRows F U) v i| = 0 := by
    refine sum_eq_zero fun i hi ↦ ?_
    rw [fit_rows,hv,ite_eq_left hi,show v (.inr i) = p i - fit F a i from rfl,
      add_sub_cancel,sub_self,abs_zero]
  rw [hz,add_zero]
  exact sum_congr rfl fun i hi ↦ by rw [fit_rows,hv,ite_eq_right (mem_sdiff.mp hi).2,add_zero]

theorem optimal (F : D → T → ℝ) (p : T → ℝ) (U : Finset T) (side : (T → E) → S)
    (hm : 0 ≤ M) (u : E) (hu : ‖u‖ = 1) (he : ∀ v, side (-v) = side v) :
    ∃ c, IsLeast (risks (addRows F U) p side M) (M*c) ∧
      IsLeast (Set.range (trimmed F p U)) c := by
  obtain ⟨c,h,⟨⟨a,ha⟩,hl⟩,_⟩ := minimax (addRows F U) p side hm u hu he
  have step (v) : c ≤ trimmed F p U v := by
    obtain ⟨w,hw⟩ := right F p U v
    exact hl ⟨w,hw⟩
  exact ⟨c,h,⟨a ∘ Sum.inl,le_antisymm ((left F p U a).trans_eq ha) (step _)⟩,
    fun _ ⟨b,hb⟩ ↦ hb ▸ step b⟩

theorem raw (p : T → ℝ) (hp : ∀ i, 0 ≤ p i) (U : Finset T)
    (v : T → E) (hv : ∀ i, ‖v i‖ ≤ M) :
    ‖output p v - ∑ i ∈ U, p i • v i‖ ≤ M * ∑ i ∈ univ \ U, p i := by
  rw [output,← sum_sdiff (subset_univ U),add_sub_cancel_right,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul_of_nonneg (hp _),mul_comm M]
  exact mul_le_mul_of_nonneg_left (hv i) (hp i)

theorem adaptive_raw (p : T → ℝ) (u : E) (hu : ‖u‖ = 1) (hm : 0 ≤ M)
    (alg : Strategy T E E) (ok : ∀ v, (∀ i, ‖v i‖ ≤ M) → ‖output p v - run v alg‖ ≤ ε) :
    ∃ U : Finset T, U.card ≤ cost 0 alg ∧ M * ∑ i ∈ univ \ U, p i ≤ ε := by
  let U := (queries 0 alg).toFinset
  let v : T → E := fun i ↦ if i ∈ U then 0 else M • u
  have hv (i) : ‖v i‖ ≤ M := by
    unfold v
    split <;> simp [hm,norm_smul,hu,abs_of_nonneg hm]
  have heq : run v alg = run (-v) alg := by
    have h (i) (hi : i ∈ queries 0 alg) : v i = 0 := ite_eq_left (List.mem_toFinset.mpr hi)
    exact (transcript alg (fun i hi ↦ (h i hi).symm : ∀ i ∈ queries 0 alg, (0:T → E) i = v i)).2.symm.trans
      (transcript alg (o:=0) (o':=-v) (fun i hi ↦ by simp [h i hi])).2
  have h₁ := ok (-v) (fun i ↦ by simpa using hv i)
  rw [← heq,show output p (-v) = -output p v from by simp [output]] at h₁
  have hy := antipodal (ok v hv) h₁
  have he : output p v = (∑ i ∈ univ \ U, p i) • M • u := by
    rw [output,← sum_sdiff (subset_univ U),sum_smul]
    have hz : ∑ i ∈ U, p i • v i = 0 := sum_eq_zero fun i hi ↦ by simp [v,hi]
    rw [hz,add_zero]
    exact sum_congr rfl fun i hi ↦ by simp [v,(mem_sdiff.mp hi).2]
  rw [he,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hm,hu,mul_one] at hy
  exact ⟨U,List.toFinset_card_le _,(mul_le_mul_of_nonneg_left (le_abs_self _) hm).trans
    (by rwa [mul_comm])⟩

end CertifiedAttention.Mixed
