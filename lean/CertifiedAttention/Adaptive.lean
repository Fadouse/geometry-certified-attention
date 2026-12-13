module

public import CertifiedAttention.Hidden

/-!
# Deterministic adaptive queries

A strategy branches on each answer, with no uniform bound on the lengths
of different branches. The complete transcript on the all-positive input
determines the set of signs that need to be held fixed.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Adaptive
open Finset Real Hidden

inductive Strategy (Q A E : Type*) where
  | stop (value : E)
  | ask (query : Q) (next : A → Strategy Q A E)

variable {Q A C E : Type*}

def run (o : Q → A) : Strategy Q A E → E
  | .stop y => y
  | .ask q f => run o (f (o q))

def queries (o : Q → A) : Strategy Q A E → List Q
  | .stop _ => []
  | .ask q f => q :: queries o (f (o q))

def cost (o : Q → A) (D : Strategy Q A E) := (queries o D).length

theorem transcript (D : Strategy Q A E) {o o' : Q → A}
    (h : ∀ q ∈ queries o D, o q = o' q) :
    queries o D = queries o' D ∧ run o D = run o' D := by
  induction D with
  | stop y => exact ⟨rfl,rfl⟩
  | ask q f ih =>
    rw [queries] at h
    have hq := h q (List.mem_cons_self ..)
    obtain ⟨ht,hr⟩ := ih (o q) (fun u hu ↦ h u (List.mem_cons_of_mem _ hu))
    simp only [queries, run, ← hq, ht, hr, and_self]

def plus (C : Type*) : C → Bool := fun _ ↦ true

def Local (oracle : (C → Bool) → Q → A) (mark : Q → C) :=
  ∀ q ω ω', ω (mark q) = ω' (mark q) → oracle ω q = oracle ω' q

variable [DecidableEq C]

def flip (U : Finset C) (i : C) : Bool := decide (i ∈ U)

theorem indistinguishable (oracle : (C → Bool) → Q → A) (mark : Q → C)
    (hl : Local oracle mark) (D : Strategy Q A E) :
    ∃ U : Finset C, U.card ≤ cost (oracle (plus C)) D ∧
      queries (oracle (plus C)) D = queries (oracle (flip U)) D ∧
      run (oracle (plus C)) D = run (oracle (flip U)) D := by
  let L := queries (oracle (plus C)) D
  refine ⟨(L.map mark).toFinset, (List.toFinset_card_le _).trans_eq (List.length_map ..), ?_⟩
  apply transcript
  intro q hq
  apply hl
  have h : mark q ∈ (L.map mark).toFinset :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨q,hq,rfl⟩)
  simp [plus, flip, h]

variable [Fintype C] [NormedAddCommGroup E] [NormedSpace ℝ E]

def response (p : C → ℝ) (H : ℝ) (ω : C → Bool) : ℝ :=
  ∑ c, p c * (digit (ω c) * H)

theorem gap (p : C → ℝ) (hp : ∑ c, p c = 1) (H : ℝ) (U : Finset C) :
    response p H (plus C) - response p H (flip U) = 2 * H * (1 - ∑ c ∈ U, p c) := by
  have h : ∑ c, (if c ∈ U then p c else 0) = ∑ c ∈ U, p c := by
    rw [← sum_filter, show univ.filter (fun c ↦ c ∈ U) = U by ext; simp]
  rw [response, response, ← h, ← hp, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ U <;> simp [plus, flip, digit, hi]
  ring

theorem two_worlds {x y : ℝ} {e v : E} {ε : ℝ} (he : ‖e‖ = 1)
    (hx : ‖x • e - v‖ ≤ ε) (hy : ‖y • e - v‖ ≤ ε) : |x-y| ≤ 2*ε := by
  have h := (norm_sub_le _ _).trans (add_le_add hx hy)
  rw [sub_sub_sub_cancel_right, ← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs] at h
  linarith

theorem lower (oracle : (C → Bool) → Q → A) (mark : Q → C)
    (hl : Local oracle mark) (D : Strategy Q A E) (p : C → ℝ) (e : E)
    {H cap ε : ℝ} (he : ‖e‖ = 1) (hp : ∑ c, p c = 1)
    (hc : 0 < cap) (hu : ∀ i, p i ≤ cap) (hε : 0 < ε) (hH : 2*ε ≤ H)
    (ok : ∀ ω, ‖response p H ω • e - run (oracle ω) D‖ ≤ ε) :
    1 / (2 * cap) ≤ (cost (oracle (plus C)) D : ℝ) := by
  obtain ⟨U, hU, _, hr⟩ := indistinguishable oracle mark hl D
  have h1 := ok (plus C)
  rw [hr] at h1
  have h := two_worlds he h1 (ok (flip U))
  apply probe_count U p hc (fun i _ ↦ hu i) _ hU
  rw [gap p hp H U] at h
  by_contra! hu'
  have hh := (le_abs_self _).trans h
  nlinarith [mul_pos (by linarith : 0 < H) (sub_pos.mpr hu')]

end CertifiedAttention.Adaptive
