module

public import Mathlib

/-!
# Finite optimal recovery and ℓ¹ duality

Take the quotient by the span of observed features in finite-dimensional
ℓ¹. A closest point and a norming functional give matching, attained primal
and dual programs, including at distance zero.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Recovery
open Finset Real WithLp

variable {T D : Type*} [Fintype T] [Fintype D]

def fit (F : D → T → ℝ) (a : D → ℝ) (i : T) := ∑ j, a j * F j i
def loss (p x : T → ℝ) := ∑ i, |p i - x i|
def gain (p w : T → ℝ) := ∑ i, p i * w i

def feasible (F : D → T → ℝ) (w : T → ℝ) :=
  (∀ i, |w i| ≤ 1) ∧ (∀ j, gain (F j) w = 0)

theorem weak (F : D → T → ℝ) (p w : T → ℝ) (a : D → ℝ)
    (h : feasible F w) : gain p w ≤ loss p (fit F a) := by
  have he : gain (fit F a) w = 0 := by
    simp only [gain, fit, Finset.sum_mul, mul_assoc]
    rw [sum_comm]
    exact sum_eq_zero fun j _ ↦ by rw [← mul_sum, show ∑ i, F j i * w i = 0 from h.2 j, mul_zero]
  rw [← sub_zero (gain p w), ← he, gain, gain, ← sum_sub_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  rw [← sub_mul]
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (h.1 i))

abbrev L1 (T : Type*) := PiLp 1 (fun _ : T ↦ ℝ)

def spanMap (F : D → T → ℝ) : (D → ℝ) →ₗ[ℝ] L1 T where
  toFun a := toLp 1 (fit F a)
  map_add' a b := by
    apply PiLp.ext
    intro i
    change fit F (a+b) i = fit F a i + fit F b i
    simp [fit, add_mul, sum_add_distrib]
  map_smul' c a := by
    apply PiLp.ext
    intro i
    change fit F (c • a) i = c * fit F a i
    simp [fit, mul_assoc, Finset.mul_sum]

omit [Fintype T] in
theorem span_feature (F : D → T → ℝ) (j : D) :
    toLp 1 (F j) ∈ LinearMap.range (spanMap F) := by
  classical
  refine ⟨fun l ↦ if l = j then 1 else 0, ?_⟩
  apply PiLp.ext
  intro i
  change fit F _ i = F j i
  simp [fit]

theorem dual_vector (S : Submodule ℝ (L1 T)) (p : T → ℝ) :
    ∃ w : T → ℝ, (∀ i, |w i| ≤ 1) ∧
      (∀ x : T → ℝ, toLp 1 x ∈ S → gain x w = 0) ∧
      gain p w = ‖S.mkQ (toLp 1 p)‖ := by
  classical
  obtain ⟨g,hg,he⟩ := exists_dual_vector'' ℝ (S.mkQ (toLp 1 p))
  let e (i : T) : T → ℝ := fun j ↦ if i = j then 1 else 0
  let w := fun i ↦ g (S.mkQ (toLp 1 (e i)))
  have h (x : T → ℝ) : gain x w = g (S.mkQ (toLp 1 x)) := by
    have hx : x = ∑ i, x i • e i := by
      ext j
      simp [e]
    conv_rhs => rw [hx, toLp_sum]
    simp only [map_sum, toLp_smul, map_smul, smul_eq_mul, gain, w]
  refine ⟨w,?_,?_,(h p).trans he⟩
  · intro i
    have hn : ‖(toLp 1 (e i) : L1 T)‖ = 1 := by
      rw [PiLp.norm_eq_of_L1]
      simp [e, apply_ite abs]
    rw [← Real.norm_eq_abs]
    exact (g.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hg).trans
      ((Submodule.Quotient.norm_mk_le S _).trans_eq hn))
  · intro x hx
    rw [h, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hx, map_zero]

theorem closest (F : D → T → ℝ) (p : T → ℝ) :
    ∃ a, loss p (fit F a) = ‖(LinearMap.range (spanMap F)).mkQ (toLp 1 p)‖ := by
  let S := LinearMap.range (spanMap F)
  obtain ⟨x, hx, hd⟩ := S.isClosed_of_finiteDimensional.exists_infDist_eq_dist
    ⟨0,S.zero_mem⟩ (toLp 1 p)
  obtain ⟨a, rfl⟩ := hx
  refine ⟨a, ?_⟩
  have h : ‖S.mkQ (toLp 1 p)‖ = Metric.infDist (toLp 1 p) (S : Set (L1 T)) :=
    QuotientAddGroup.norm_mk (S := S.toAddSubgroup) _
  rw [h, hd, dist_eq_norm, PiLp.norm_eq_of_L1]
  simp only [loss, Real.norm_eq_abs]
  rfl

/-- A matching pair certifies both extrema. -/
theorem duality (F : D → T → ℝ) (p : T → ℝ) :
    ∃ a w, feasible F w ∧ loss p (fit F a) = gain p w ∧
      IsLeast (Set.range (fun b ↦ loss p (fit F b))) (loss p (fit F a)) ∧
      IsGreatest {r | ∃ z, feasible F z ∧ gain p z = r} (gain p w) := by
  obtain ⟨a,ha⟩ := closest F p
  obtain ⟨w,hw,hz,hg⟩ := dual_vector (LinearMap.range (spanMap F)) p
  have hf : feasible F w := ⟨hw,fun j ↦ hz _ (span_feature F j)⟩
  have he := ha.trans hg.symm
  refine ⟨a,w,hf,he,⟨⟨a,rfl⟩,?_⟩,⟨⟨w,hf,rfl⟩,?_⟩⟩
  · rintro _ ⟨b,rfl⟩
    exact he.le.trans (weak F p w b hf)
  · rintro _ ⟨z,hz,rfl⟩
    exact (weak F p z a hz).trans_eq he

end CertifiedAttention.Recovery
