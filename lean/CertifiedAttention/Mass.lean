module

public import CertifiedAttention.Oracle
public import CertifiedAttention.Tree

/-!
# From local responses to actual dense outputs and probe counts

All points of one cell share one hidden sign. No uniformity of attention
masses is assumed. A bound on the largest row weight controls all cells.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Oracle
open Finset Real Adaptive Hidden

variable {T C J D E Q A : Type*} [Fintype T] [Fintype C] [Fintype J] [Fintype D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : C × J ≃ T) (f : C → J → ℝ) (s : T → ℝ)

def cell (c : C) := ∑ j, exp (s (e (c,j)))
def total := ∑ t, exp (s t)
def weight (c : C) := cell e s c / total s
def dense (v : T → ℝ) := (∑ t, exp (s t) * v t) / total s
def Signal (H : ℝ) := ∀ c, ∑ j, exp (s (e (c,j))) * f c j = cell e s c * H

theorem expand (v : T → ℝ) (u : E) :
    Tree.softmax s (fun i ↦ v i • u) = dense s v • u := by
  simp only [Tree.softmax, dense, total, smul_smul, div_eq_inv_mul, ← sum_smul]

theorem respond {H : ℝ} (h : Signal e f s H) (ω : C → Bool) :
    dense s (assign e f ω) = response (weight e s) H ω := by
  rw [dense, ← e.sum_comp, Fintype.sum_prod_type, sum_div, response]
  refine sum_congr rfl fun c _ ↦ ?_
  simp only [assigned, mul_left_comm _ (digit (ω c)), ← mul_sum, h c, weight]
  ring

theorem decompose : total s = ∑ c, cell e s c := by
  rw [total, ← e.sum_comp, Fintype.sum_prod_type]
  rfl

variable [Nonempty C] [Nonempty J]

omit [Nonempty C] [Fintype C] [Fintype T] in
theorem cell_pos (c : C) : 0 < cell e s c := sum_pos (fun _ _ ↦ exp_pos _) univ_nonempty

include e in
theorem total_pos : 0 < total s := by
  rw [decompose e]
  exact sum_pos (fun i _ ↦ cell_pos e s i) univ_nonempty

theorem normalized : ∑ c, weight e s c = 1 := by
  simp only [weight, ← sum_div, ← decompose, div_self (total_pos e s).ne']

def Spread (s : T → ℝ) (a : ℝ) :=
  ∀ i, a * exp (s i) ≤ total s / Fintype.card T

/-- A row bound transfers to any equal-size partition, including quartets. -/
theorem cap {a : ℝ} (ha : 0 < a) (hs : Spread s a) (c : C) :
    weight e s c ≤ 1 / (a * Fintype.card C) := by
  have h : a * cell e s c ≤ (Fintype.card J:ℝ) * (total s / Fintype.card T) := by
    simpa only [cell,mul_sum,sum_const,card_univ,nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun j _ ↦ hs (e (c,j)))
  rw [← Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul] at h
  rw [weight, div_le_div_iff₀ (total_pos e s) (by positivity)]
  field_simp at h
  linarith

variable [DecidableEq C]

/-- Common to the local tree and the additional-raw-read model. -/
theorem forced (o : (C → Bool) → Q → A) (mark : Q → C) (ho : Local o mark)
    (alg : Strategy Q A E) (u : E) (hu : ‖u‖ = 1) {H a ε : ℝ}
    (h : Signal e f s H) (ha : 0 < a) (hs : Spread s a) (he : 0 < ε) (hH : 2*ε ≤ H)
    (ok : ∀ ω, ‖dense s (assign e f ω) • u - run (o ω) alg‖ ≤ ε) :
    a * Fintype.card C / 2 ≤ (cost (o (plus C)) alg : ℝ) := by
  have hl := lower o mark ho alg (weight e s) u hu (normalized e s)
    (by positivity) (cap e s ha hs) he hH (fun ω ↦ by rw [← respond e f s h]; exact ok ω)
  refine le_trans (le_of_eq ?_) hl
  field_simp

theorem tree_forced (k : T → D → ℝ) (r : ℕ) (node : Q → Finset T)
    (hv : Vanish e f k r) (hp : ∀ q, Nested e (node q))
    (alg : Strategy Q (Reply D r) E) (u : E) (hu : ‖u‖ = 1) {H a ε : ℝ}
    (h : Signal e f s H) (ha : 0 < a) (hs : Spread s a) (he : 0 < ε) (hH : 2*ε ≤ H)
    (ok : ∀ ω, ‖dense s (assign e f ω) • u -
      run (fun q ↦ read k r (node q) (assign e f ω)) alg‖ ≤ ε) :
    a * Fintype.card C / 2 ≤
      (cost (fun q ↦ read k r (node q) (assign e f (plus C))) alg : ℝ) := by
  obtain ⟨mark,hl⟩ := locality e f k r hv node hp
  exact forced e f s _ mark hl alg u hu h ha hs he hH ok

end CertifiedAttention.Oracle
