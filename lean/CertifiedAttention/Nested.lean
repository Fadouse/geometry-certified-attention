module

public import CertifiedAttention.Plans

/-!
# Fixed purchases with nested and uncovered cells

Use one common set of candidate coefficients for all subproblems. A
summary adds an arbitrary vector to the inherited coefficient. A leaf
can be left as predicted, or an individual read can cancel its error.
A split adds the two children's losses and counts. The offer constructor
marks the locations at which an extra vector is available.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Nested
open Real Finset Recovery Mixed

variable {T D : Type} [DecidableEq T] [Fintype T] [Fintype D]
    (F : D → T → ℝ) (p : T → ℝ)

def err (S : Finset T) (a : D → ℝ) := ∑ i ∈ S, |p i - fit F a i|

def covers (L : Finset (D → ℝ)) :=
  ∀ (S : Finset T) (a : D → ℝ), ∃ b ∈ L, err F p S b ≤ err F p S a

theorem dictionary :
    ∃ L, covers F p L ∧ L.card ≤
      ∑ i ∈ range (Fintype.card D+1), (Fintype.card T).choose i := by
  classical
  let can (B : Finset T) := ∃ a, B ⊆ zeros F p a
  let rep (B : Finset T) := if h : can B then h.choose else 0
  let all := (range (Fintype.card D+1)).biUnion fun i ↦ powersetCard i (univ : Finset T)
  refine ⟨all.image rep,?_,?_⟩
  · intro S a
    obtain ⟨c,hc,hmin⟩ := interpolate F p (univ \ S)
    obtain ⟨B,hB,hZ,he⟩ := small_basis F p c hc
    have hb : B ∈ all := mem_biUnion.mpr ⟨B.card,mem_range.mpr (Nat.lt_succ_iff.mpr hB),
      mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
    have hm : B ⊆ zeros F p (rep B) := by
      have hh : can B := ⟨c,hZ⟩
      rw [show rep B = hh.choose from dite_eq_left hh]
      exact hh.choose_spec
    have eq := he (rep B) (fun i hi ↦ (mem_filter.mp (hm hi)).2)
    have hcomp : univ \ (univ \ S) = S := by ext i; simp
    refine ⟨_,mem_image.mpr ⟨B,hb,rfl⟩,?_⟩
    simpa only [err,eq,trimmed,hcomp] using hmin a
  · refine card_image_le.trans (card_biUnion_le.trans ?_)
    simp [card_powersetCard]

inductive Tree (T : Type)
  | row (i : T)
  | pair (l r : Tree T)
  | offer (s : Tree T)

def support : Tree T → Finset T
  | .row i => {i}
  | .pair l r => support l ∪ support r
  | .offer s => support s

def valid : Tree T → Prop
  | .row _ => True
  | .pair l r => valid l ∧ valid r ∧ Disjoint (support l) (support r)
  | .offer s => valid s

def possible : Tree T → (D → ℝ) → ℕ → ℕ → ℝ → Prop
  | .row i,a,m,k,x => m=0 ∧ ((k=0 ∧ |p i-fit F a i| ≤ x) ∨ (k=1 ∧ 0 ≤ x))
  | .pair l r,a,m,k,x => ∃ i ∈ range (m+1), ∃ j ∈ range (k+1), ∃ u v : ℝ,
      possible l a i j u ∧ possible r a (m-i) (k-j) v ∧ u+v ≤ x
  | .offer s,a,m,k,x => possible s a m k x ∨
      (0 < m ∧ ∃ d, possible s (a+d) (m-1) k x)

variable (L : Finset (D → ℝ))

def dp : Tree T → (D → ℝ) → ℕ → ℕ → WithTop ℝ
  | .row i,a,m,k =>
    if m=0 then (if k=0 then ↑|p i-fit F a i| else if k=1 then 0 else ⊤) else ⊤
  | .pair l r,a,m,k =>
    (range (m+1)).inf fun i ↦ (range (k+1)).inf fun j ↦
      dp l a i j + dp r a (m-i) (k-j)
  | .offer s,a,m,k => min (dp s a m k)
      (if 0 < m then L.inf fun b ↦ dp s b (m-1) k else ⊤)

omit [Fintype T] [DecidableEq T] in
theorem row_iff (i : T) (a : D → ℝ) (m k : ℕ) (x : ℝ) :
    dp F p L (.row i) a m k ≤ x ↔ possible F p (.row i) a m k x := by
  by_cases h : m=0 <;> by_cases h₀ : k=0 <;> by_cases h₁ : k=1 <;>
    simp_all [dp,possible]

omit [Fintype T] [DecidableEq T] in
theorem pair_iff (l r : Tree T) (a : D → ℝ) (m k : ℕ) (x : ℝ) :
    dp F p L (.pair l r) a m k ≤ x ↔
    ∃ i ∈ range (m+1), ∃ j ∈ range (k+1), ∃ u v : ℝ,
      dp F p L l a i j ≤ u ∧ dp F p L r a (m-i) (k-j) ≤ v ∧ u+v ≤ x := by
  simp only [dp,Finset.inf_le_iff (a:=(x:WithTop ℝ)) (WithTop.coe_lt_top x),splitting]

omit [Fintype T] [DecidableEq T] in
theorem offer_iff (s : Tree T) (a : D → ℝ) (m k : ℕ) (x : ℝ) :
    dp F p L (.offer s) a m k ≤ x ↔
    dp F p L s a m k ≤ x ∨ (0 < m ∧ ∃ b ∈ L, dp F p L s b (m-1) k ≤ x) := by
  by_cases h : 0 < m <;> simp [dp,h,Finset.inf_le_iff (a:=(x:WithTop ℝ)) (WithTop.coe_lt_top x)]

omit [Fintype T] [DecidableEq T] in
theorem sound (s : Tree T) (a : D → ℝ) (m k : ℕ) (x : ℝ)
    (h : dp F p L s a m k ≤ x) : possible F p s a m k x := by
  induction s generalizing a m k x with
  | row i => exact (row_iff F p L i a m k x).mp h
  | pair l r hl hr =>
    obtain ⟨i,hi,j,hj,u,v,hu,hv,hs⟩ := (pair_iff _ _ _ _ _ _ _ _ _).mp h
    exact ⟨i,hi,j,hj,u,v,hl _ _ _ _ hu,hr _ _ _ _ hv,hs⟩
  | offer s ih =>
    rcases (offer_iff _ _ _ _ _ _ _ _).mp h with h|⟨hm,b,_,hb⟩
    · exact Or.inl (ih _ _ _ _ h)
    · exact Or.inr ⟨hm,b-a,by rw [add_sub_cancel]; exact ih _ _ _ _ hb⟩

omit [Fintype T] in
/-- Only the unread rows without a purchased ancestor inside s still
depend on the incoming coefficients. Keep precisely these rows in S. -/
theorem transfer (hL : covers F p L) (s : Tree T) (hs : valid s)
    (a : D → ℝ) (m k : ℕ) (x : ℝ) (h : possible F p s a m k x) :
    ∃ S ⊆ support s, ∀ b, dp F p L s b m k ≤
      ((x + err F p S b - err F p S a : ℝ) : WithTop ℝ) := by
  induction s generalizing a m k x with
  | row i =>
    obtain ⟨rfl,(⟨rfl,hx⟩|⟨rfl,hx⟩)⟩ := h
    · refine ⟨{i},Subset.rfl,fun b ↦ (row_iff _ _ _ _ _ _ _ _).mpr ?_⟩
      exact ⟨rfl,Or.inl ⟨rfl,by simp [err]; linarith⟩⟩
    · refine ⟨∅,empty_subset _,fun b ↦ (row_iff _ _ _ _ _ _ _ _).mpr ?_⟩
      exact ⟨rfl,Or.inr ⟨rfl,by simpa [err] using hx⟩⟩
  | pair l r hl hr =>
    obtain ⟨h₁,h₂,hd⟩ := hs
    obtain ⟨i,hi,j,hj,u,v,hu,hv,hx⟩ := h
    obtain ⟨A,hA,H⟩ := hl h₁ _ _ _ _ hu
    obtain ⟨B,hB,K⟩ := hr h₂ _ _ _ _ hv
    have hab := Disjoint.mono hA hB hd
    refine ⟨A ∪ B,union_subset_union hA hB,fun b ↦ (pair_iff _ _ _ _ _ _ _ _ _).mpr ?_⟩
    refine ⟨i,hi,j,hj,_,_,H b,K b,?_⟩
    unfold err
    rw [sum_union hab,sum_union hab]
    linarith
  | offer s ih =>
    rcases h with h|⟨hm,d,h⟩
    · obtain ⟨S,hS,H⟩ := ih hs _ _ _ _ h
      exact ⟨S,hS,fun b ↦ (offer_iff _ _ _ _ _ _ _ _).mpr (.inl (H b))⟩
    · obtain ⟨S,_,H⟩ := ih hs _ _ _ _ h
      obtain ⟨b,hb,he⟩ := hL S (a+d)
      refine ⟨∅,empty_subset _,fun _ ↦ (offer_iff _ _ _ _ _ _ _ _).mpr ?_⟩
      refine Or.inr ⟨hm,b,hb,(H b).trans (WithTop.coe_le_coe.mpr ?_)⟩
      simp [err] at he ⊢
      linarith

omit [Fintype T] in
theorem optimal (hL : covers F p L) (s : Tree T) (hs : valid s)
    (m k : ℕ) (x : ℝ) :
    dp F p L s 0 m k ≤ x ↔ possible F p s 0 m k x := by
  refine ⟨sound F p L _ _ _ _ _,fun h ↦ ?_⟩
  obtain ⟨S,_,hp⟩ := transfer F p L hL s hs _ _ _ _ h
  simpa using hp 0

end CertifiedAttention.Nested
