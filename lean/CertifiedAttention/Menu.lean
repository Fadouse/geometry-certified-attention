module

public import CertifiedAttention.Tariff

/-!
# Public selection among finitely many hierarchies

Truncation applies also to a tree that would not have been selected
on a given input. A single union of marks fixes the whole menu. The
remaining signs can realize more separated targets than there are trees.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Menu
open Finset Adaptive Hidden CertifiedAttention.Random

variable {Q A C E : Type*} {m n : ℕ} {κ ε H : ℝ}

def trim (x : E) : ℕ → Strategy Q A E → Strategy Q A E
  | _, .stop y => .stop y
  | 0, .ask _ _ => .stop x
  | n+1, .ask q next => .ask q fun a ↦ trim x n (next a)

theorem trimmed (x : E) (o : Q → A) (D : Strategy Q A E) (n : ℕ) :
    cost o (trim x n D) ≤ n ∧ (cost o D ≤ n → run o (trim x n D) = run o D) := by
  induction D generalizing n with
  | stop => simp [trim,cost,queries]
  | ask q next ih =>
    cases n with
    | zero => simp [trim,cost,queries]
    | succ n =>
      simpa only [trim,cost,queries,List.length_cons,run,Nat.succ_le_succ_iff] using ih (o q) n

variable [DecidableEq C] [Fintype C]

omit [Fintype C] in
theorem approximate (p : C → ℝ) (hc : 0 ≤ κ) (hu : ∀ i, p i ≤ κ)
    (s : Finset C) (a : ℝ) (h₀ : 0 ≤ a) (ha : a ≤ ∑ i ∈ s, p i) :
    ∃ t ⊆ s, a ≤ ∑ i ∈ t, p i ∧ ∑ i ∈ t, p i ≤ a + κ := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,subset_rfl,ha,by rw [sum_empty]; linarith⟩
  | insert i s hi ih =>
    by_cases h : a ≤ ∑ j ∈ s, p j
    · obtain ⟨t,ht,h₁,h₂⟩ := ih h
      exact ⟨t,ht.trans (subset_insert _ _),h₁,h₂⟩
    · exact ⟨_,subset_rfl,ha,by rw [sum_insert hi]; linarith [hu i]⟩

theorem spaced (p : C → ℝ) (hp : ∑ i, p i = 1) (hm : 0 < m)
    (hu : ∀ i, p i ≤ 1/(4*m:ℝ)) (he : 0 < ε) (hs : 8*m*ε ≤ H)
    (U : Finset C) (hU : ∑ i ∈ U, p i ≤ 1/2) :
    ∃ ω : Fin (m+1) → Input C, (∀ i c, c ∈ U → ω i c = true) ∧
      ∀ i j, i < j → 2*ε < |response p H (ω i) - response p H (ω j)| := by
  have hm' : 0 < (m:ℝ) := by positivity
  let x (i : Fin (m+1)) := (i.val:ℝ)/(2*m)
  have h (i : Fin (m+1)) : x i ≤ ∑ j ∈ univ \ U, p j := by
    have h' : x i ≤ 1/2 := by
      unfold x
      rw [div_le_iff₀ (by positivity : (0:ℝ)<2*m)]
      have hle : (i.val:ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ i.isLt
      linarith
    linarith [sum_sdiff (f:=p) (subset_univ U)]
  choose S hsub hlo hhi using fun i ↦ approximate p (by positivity) hu
    (univ \ U) (x i) (by unfold x; positivity) (h i)
  let ω := fun i ↦ flip (univ \ S i)
  refine ⟨ω,fun i c hc ↦ ?_,fun i j hij ↦ ?_⟩
  · have hnot : c ∉ S i := fun hc' ↦ (mem_sdiff.mp (hsub i hc')).2 hc
    simp [ω,Adaptive.flip,hnot]
  have hg (k) : response p H (plus C) - response p H (ω k) =
      2*H*(∑ c ∈ S k, p c) := by
    unfold ω
    rw [gap p hp]
    have heq : 1-(∑ c ∈ univ \ S k, p c) = ∑ c ∈ S k, p c := by
      linarith [sum_sdiff (f:=p) (subset_univ (S k))]
    rw [heq]
  have hx : 1/(2*m:ℝ) ≤ x j-x i := by
    unfold x
    rw [← sub_div,div_le_div_iff_of_pos_right (by positivity)]
    have hlt : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
    linarith
  have hgap : 1/(4*m:ℝ) ≤ ∑ c ∈ S j, p c - ∑ c ∈ S i, p c := by
    have hq : 2*(1/(4*m:ℝ)) = 1/(2*m:ℝ) := by field_simp;ring
    linarith [hlo j,hhi i]
  have hH : 0 < H := lt_of_lt_of_le (by positivity) hs
  have bound := mul_le_mul hs hgap (by positivity) hH.le
  rw [show 8*(m:ℝ)*ε*(1/(4*m:ℝ)) = 2*ε by field_simp;ring] at bound
  exact lt_of_lt_of_le (by linarith only [hg i,hg j,bound,he]) (le_abs_self _)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem price (p : C → ℝ) (hp : ∑ i, p i = 1) (hc : 0 < κ) (hu : ∀ i, p i ≤ κ)
    (hm : 0 < m) (hk : κ ≤ 1/(4*m:ℝ)) (he : 0 < ε) (hs : 8*m*ε ≤ H)
    (o : Fin m → Input C → Q → A) (mark : Fin m → Q → C)
    (locality : ∀ i, Local (o i) (mark i))
    (D : Fin m → Strategy Q A E) (select : Input C → Fin m) (u : E) (hu' : ‖u‖ = 1)
    (ok : ∀ w, let i := select w
      cost (o i w) (D i) ≤ n ∧ ‖response p H w • u - run (o i w) (D i)‖ ≤ ε) :
    1 / (2*κ) ≤ (m:ℝ)*n := by
  let F := fun i ↦ trim 0 n (D i)
  let S := fun i ↦ touched (o i) (mark i) (F i) (plus C)
  let U := univ.biUnion S
  have card : U.card ≤ m*n := by
    simpa only [card_univ,Fintype.card_fin] using
      card_biUnion_le_card_mul univ S n (fun i _ ↦
        (size _ _ _ _).trans (trimmed 0 _ (D i) n).1)
  by_contra! hsmall
  have hm' : ∑ i ∈ U, p i ≤ 1/2 := by
    by_contra! hx
    have h := probe_count U p hc (fun i _ ↦ hu i) hx.le card
    rw [Nat.cast_mul] at h
    exact hsmall.not_ge h
  obtain ⟨w,hw,hgap⟩ := spaced p hp hm (fun i ↦ (hu i).trans hk) he hs U hm'
  have result (i : Fin (m+1)) :
      let j := select (w i)
      ‖response p H (w i) • u - run (o j (plus C)) (F j)‖ ≤ ε := by
    let j := select (w i)
    have e : replace (S j) (plus C) (w i) = w i := by
      funext c
      by_cases h : c ∈ S j
      · rw [replace,ite_eq_left h,plus,hw i c (mem_biUnion.mpr ⟨j,mem_univ _,h⟩)]
      · rw [replace,ite_eq_right h]
    have hr : run (o j (replace (S j) (plus C) (w i))) (F j) =
        run (o j (plus C)) (F j) := (stable _ _ _ (locality j) _ _).2
    rw [e] at hr
    change ‖_ - run (o j (plus C)) (F j)‖ ≤ ε
    rw [← hr,show run (o j (w i)) (F j) = _ from
      (trimmed 0 _ (D j) n).2 (ok (w i)).1]
    exact (ok (w i)).2
  obtain ⟨i,j,hij,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i ↦ select (w i))
    (by simp)
  have h₁ := result i
  change select (w i) = select (w j) at eq
  dsimp only at h₁
  rw [eq] at h₁
  have hh := two_worlds hu' h₁ (result j)
  rcases lt_or_gt_of_ne hij with h | h
  · exact (hgap i j h).not_ge hh
  · rw [abs_sub_comm] at hh
    exact (hgap j i h).not_ge hh

end CertifiedAttention.Menu
