module

public import CertifiedAttention.RandomRate

/-!
# Replies priced by the number of signs they can expose

Simulation works for adaptive trees, including repeated queries. Expanding a
reply into sign reads transfers the deterministic and randomized lower bounds
without assuming independence between probes.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Price
open Finset Adaptive CertifiedAttention.Random Program MeasureTheory

variable {Q A C E : Type*}

def spend (fee : Q → ℝ) (o : Q → A) (D : Strategy Q A E) :=
  ((queries o D).map fee).sum

def covers (o : Input C → Q → A) (fee : Q → ℝ) (K : ℝ) :=
  ∀ q, ∃ s : Finset C, (s.card:ℝ) ≤ K * fee q ∧
    ∀ w v : Input C, (∀ i ∈ s, w i = v i) → o w q = o v q

theorem simulate (o : Input C → Q → A) (fee : Q → ℝ) {K : ℝ}
    (h : covers o fee K) (D : Strategy Q A E) :
    ∃ F : Strategy C Bool E, ∀ w, run w F = run (o w) D ∧
      (cost w F:ℝ) ≤ K * spend fee (o w) D := by
  classical
  induction D with
  | stop y => exact ⟨.stop y, by simp [run,cost,queries,spend]⟩
  | ask q next ih =>
    choose f hf using ih
    obtain ⟨S,hS,ho⟩ := h q
    let extend (a : S → Bool) (i : C) := if h : i ∈ S then a ⟨i,h⟩ else false
    obtain ⟨get,hg⟩ := batch (fun i : S ↦ i.val) (fun a ↦ o (extend a) q)
    refine ⟨follow f get,fun w ↦ ?_⟩
    have he : run w get = o w q := by
      rw [(hg w).1]
      apply ho
      intro i hi
      simp [extend,hi]
    rw [(run_follow f get w).1,(run_follow f get w).2,he,(hg w).2,Fintype.card_coe]
    refine ⟨(hf _ _).1,?_⟩
    simpa only [spend,queries,List.map_cons,List.sum_cons,mul_add,Nat.cast_add] using
      add_le_add hS (hf (o w q) w).2

variable [Fintype C] [DecidableEq C] [Nonempty C] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {H κ K ε δ W : ℝ}

omit [Nonempty C] in
theorem deterministic (o : Input C → Q → A) (fee : Q → ℝ)
    (cover : covers o fee K) (D : Strategy Q A E) (p : C → ℝ) (u : E)
    (hu : ‖u‖ = 1) (hp : ∑ i, p i = 1) (hc : 0 < κ) (cap : ∀ i, p i ≤ κ)
    (he : 0 < ε) (hH : 2*ε ≤ H)
    (ok : ∀ w, ‖response p H w • u - run (o w) D‖ ≤ ε) :
    1/(2*κ) ≤ K * spend fee (o (plus C)) D := by
  obtain ⟨F,hF⟩ := simulate o fee cover D
  exact (Adaptive.lower (fun w ↦ w) id (fun _ _ _ h ↦ h) F p u hu hp hc cap he hH
    (fun w ↦ by rw [(hF w).1]; exact ok w)).trans (hF _).2

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

def works (D : Ω → Strategy Q A E) (o : Q → A) (fee : Q → ℝ)
    (target : E) (ε δ W : ℝ) :=
  (∀ z, spend fee o (D z) ≤ W) ∧
  Integrable (fun z ↦ miss ε ‖target - run o (D z)‖) μ ∧
  ∫ z, miss ε ‖target - run o (D z)‖ ∂μ ≤ δ

theorem randomized (o : Input C → Q → A) (fee : Q → ℝ)
    (cover : covers o fee K) (hK : 0 ≤ K) (hW : 0 ≤ W) (D : Ω → Strategy Q A E)
    (p : C → ℝ) (u : E) (hu : ‖u‖ = 1) (hp : ∑ i, p i = 1)
    (hc : 0 < κ) (cap : ∀ i, p i ≤ κ) (he : 0 < ε) (hd : δ < 1/2)
    (hs : 16*(Fintype.card C:ℝ)*(2*ε)^2 ≤ H^2)
    (ok : ∀ w, works μ D (o w) fee (response p H w • u) ε δ W) :
    1/(2*κ) ≤ (repetitions δ:ℝ) * (K*W) := by
  choose f hf using fun z ↦ simulate o fee cover (D z)
  have hb (w : Input C) : succeeds μ f w (response p H w • u) ε δ ⌊K*W⌋₊ := by
    refine ⟨fun z ↦ Nat.le_floor ((hf z w).2.trans
      (mul_le_mul_of_nonneg_left ((ok w).1 z) hK)),?_⟩
    simpa only [fun z ↦ (hf z w).1] using (ok w).2
  have hw : 0 ≤ K*W := mul_nonneg hK hW
  exact (amplified_forced μ p hp hc cap (fun w ↦ w) id (fun _ _ _ h ↦ h)
    f u hu he hs hd hb).trans (mul_le_mul_of_nonneg_left (Nat.floor_le hw) (by positivity))

end CertifiedAttention.Price
