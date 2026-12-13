module

public import CertifiedAttention.Trimmed

/-!
# Minimum risk over partitions into tree nodes

A finite cell cost is the best fit for that many individual rows.
Infinity records infeasible counts. The dynamic program keeps both
counts, so the price of a summary need not be integral.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Mixed
open Finset

abbrev Curve := ℕ → WithTop ℝ

variable {T D : Type*} [Fintype T] [DecidableEq T] [Fintype D]
    (F : D → T → ℝ) (p : T → ℝ)

def quoteCell : Curve := fun k ↦
  if h : k ≤ Fintype.card T then
    let best := select_rows F p k h
    ↑(trimmed F p best.choose best.choose_spec.2.choose)
  else ⊤

theorem cell_iff (k : ℕ) (x : ℝ) : quoteCell F p k ≤ x ↔
    ∃ U : Finset T, U.card = k ∧ ∃ a, trimmed F p U a ≤ x := by
  rw [quoteCell]
  split
  next h =>
    let best := select_rows F p k h
    rw [WithTop.coe_le_coe]
    exact ⟨fun ok ↦ ⟨_,best.choose_spec.1,_,ok⟩,by
      rintro ⟨U,hU,a,ha⟩
      exact (best.choose_spec.2.choose_spec.2.1 U hU a).trans ha⟩
  next h =>
    refine iff_of_false (not_le_of_gt (WithTop.coe_lt_top _)) ?_
    rintro ⟨U,rfl,_⟩
    exact h (card_le_univ _)

inductive Cuts
  | tip (f : Curve)
  | fork (f : Curve) (l r : Cuts)

def permitted : Cuts → ℕ → ℕ → ℝ → Prop
  | .tip f, m, k, x => m=1 ∧ f k ≤ x
  | .fork f l r, m, k, x =>
    (m=1 ∧ f k ≤ x) ∨
    ∃ i ∈ range (m+1), ∃ j ∈ range (k+1), ∃ u v : ℝ,
      permitted l i j u ∧ permitted r (m-i) (k-j) v ∧ u+v ≤ x

def buy (f : Curve) (m k : ℕ) : WithTop ℝ := if m=1 then f k else ⊤

def table : Cuts → ℕ → ℕ → WithTop ℝ
  | .tip f, m, k => buy f m k
  | .fork f l r, m, k =>
    min (buy f m k) ((range (m+1)).inf fun i ↦ (range (k+1)).inf fun j ↦
      table l i j + table r (m-i) (k-j))

theorem splitting (a b : WithTop ℝ) (x : ℝ) :
    a+b ≤ x ↔ ∃ u v : ℝ, a ≤ u ∧ b ≤ v ∧ u+v ≤ x := by
  constructor
  · intro h
    have hn := WithTop.add_ne_top.mp (ne_top_of_le_ne_top (WithTop.coe_ne_top) h)
    lift a to ℝ using hn.1
    lift b to ℝ using hn.2
    exact ⟨a,b,le_rfl,le_rfl,WithTop.coe_le_coe.mp h⟩
  · rintro ⟨u,v,hu,hv,h⟩
    exact (add_le_add hu hv).trans (WithTop.coe_le_coe.mpr h)

theorem buy_iff (f : Curve) (m k : ℕ) (x : ℝ) :
    buy f m k ≤ x ↔ m=1 ∧ f k ≤ x := by
  by_cases h : m=1 <;> simp [buy,h]

theorem table_iff (t : Cuts) (m k : ℕ) (x : ℝ) :
    table t m k ≤ x ↔ permitted t m k x := by
  induction t generalizing m k x with
  | tip f => exact buy_iff f m k x
  | fork f l r hl hr =>
    simp only [permitted,table,min_le_iff,buy_iff,Finset.inf_le_iff (a:=(x:WithTop ℝ)) (WithTop.coe_lt_top x),
      splitting,hl,hr]

end CertifiedAttention.Mixed
