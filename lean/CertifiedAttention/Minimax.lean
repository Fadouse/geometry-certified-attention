module

public import CertifiedAttention.Duality

/-!
# Minimax recovery with arbitrary sign-invariant side information

A decoder is any function of the moment vector and the additional information.
There are no linearity, computability or continuity restrictions on decoders.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Recovery
open Finset Real

variable {T D E S : Type*} [Fintype T] [Fintype D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : D → T → ℝ) (p : T → ℝ) (side : (T → E) → S)

def output (x : T → ℝ) (v : T → E) := ∑ i, x i • v i
def observe (v : T → E) (j : D) := output (F j) v
def risks (M : ℝ) : Set ℝ :=
  {r | ∃ decode : (D → E) → S → E, ∀ v : T → E, (∀ i, ‖v i‖ ≤ M) →
    ‖output p v - decode (observe F v) (side v)‖ ≤ r}

theorem predict (a : D → ℝ) (v : T → E) :
    output a (observe F v) = output (fit F a) v := by
  simp only [output, observe, fit, smul_sum, sum_smul, smul_smul]
  rw [sum_comm]

theorem risk_upper {M : ℝ} (a : D → ℝ) :
    M * loss p (fit F a) ∈ risks F p side M := by
  refine ⟨fun y _ ↦ output a y, fun v hv ↦ ?_⟩
  dsimp only
  rw [predict, output, output, ← sum_sub_distrib, loss, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
  rw [← sub_smul, norm_smul, Real.norm_eq_abs, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _)

theorem antipodal {x y : E} {r : ℝ} (hx : ‖x-y‖ ≤ r) (hy : ‖-x-y‖ ≤ r) : ‖x‖ ≤ r := by
  have h := (norm_sub_le (x-y) (-x-y)).trans (add_le_add hx hy)
  rw [show x-y-(-x-y) = x+x by abel, ← two_smul ℝ, norm_smul] at h
  norm_num at h
  linarith

omit [Fintype D] in
theorem risk_lower {M r : ℝ} (hM : 0 ≤ M) (e : E) (he : ‖e‖ = 1)
    (even : ∀ v, side (-v) = side v) (w : T → ℝ) (hw : feasible F w)
    (hr : r ∈ risks F p side M) : M * gain p w ≤ r := by
  obtain ⟨decode,h⟩ := hr
  let v := fun i ↦ w i • M • e
  have hv (i : T) : ‖v i‖ ≤ M := by
    rw [show v i = w i • M • e by rfl, norm_smul, norm_smul, he, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hM]
    exact mul_le_of_le_one_left hM (hw.1 i)
  have hv' (i : T) : ‖(-v) i‖ ≤ M := by simpa using hv i
  have hout (a : T → ℝ) : output a v = gain a w • M • e := by
    simp only [output, v, gain, sum_smul, mul_smul]
  have hnegative (a : T → ℝ) : output a (-v) = -output a v := by
    simp [output]
  have hobs : observe F (-v) = observe F v := by
    funext j
    rw [observe, observe, hnegative, hout, hw.2, zero_smul, neg_zero]
  have hn := h (-v) hv'
  rw [hnegative, hobs, even] at hn
  have ha := antipodal (h v hv) hn
  rw [hout, norm_smul, norm_smul, he, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hM, mul_comm] at ha
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) hM).trans ha

theorem matching {M : ℝ} (hM : 0 ≤ M) (e : E) (he : ‖e‖ = 1)
    (even : ∀ v, side (-v) = side v) (a : D → ℝ) (w : T → ℝ)
    (hw : feasible F w) (heq : loss p (fit F a) = gain p w) :
    IsLeast (risks F p side M) (M * loss p (fit F a)) := by
  refine ⟨risk_upper F p side a, fun r hr ↦ ?_⟩
  rw [heq]
  exact risk_lower F p side hM e he even w hw hr

/-- Equation (9) for vector-valued outputs and arbitrary known features. -/
theorem minimax {M : ℝ} (hM : 0 ≤ M) (e : E) (he : ‖e‖ = 1)
    (even : ∀ v, side (-v) = side v) :
    ∃ c, IsLeast (risks F p side M) (M*c) ∧
      IsLeast (Set.range (fun a ↦ loss p (fit F a))) c ∧
      IsGreatest {r | ∃ w, feasible F w ∧ gain p w = r} c := by
  obtain ⟨a,w,hw,heq,hl,hg⟩ := duality F p
  exact ⟨_,matching F p side hM e he even a w hw heq,hl,heq.symm ▸ hg⟩

end CertifiedAttention.Recovery
