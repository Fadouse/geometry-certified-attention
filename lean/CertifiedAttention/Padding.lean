module

public import CertifiedAttention.Program

/-!
# Isometric padding and exact simulation of ambient moments

Each monomial on the padded grid is either its restriction to the
intrinsic axes or zero. No probe needs to be added to pass between
the two representations of the reply.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Padding
open Finset Real Oracle Program Readout

variable {D Z T E : Type*} [Fintype D] [Fintype Z] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {r : ℕ}

def pad (Z : Type*) (x : D → ℝ) : D ⊕ Z → ℝ := Sum.elim x (fun _ ↦ 0)

def vector (Z : Type*) (x : EuclideanSpace ℝ D) : EuclideanSpace ℝ (D ⊕ Z) :=
  WithLp.toLp 2 (pad Z x.ofLp)

def restrict (q : EuclideanSpace ℝ (D ⊕ Z)) : EuclideanSpace ℝ D :=
  WithLp.toLp 2 (fun i ↦ q (Sum.inl i))

theorem isometry (Z : Type*) [Fintype Z] (x y : EuclideanSpace ℝ D) :
    ‖vector Z x - vector Z y‖ = ‖x-y‖ := by
  simp [vector,pad,EuclideanSpace.norm_eq,Fintype.sum_sum_type]

theorem vector_norm (Z : Type*) [Fintype Z] (q : EuclideanSpace ℝ D) :
    ‖vector Z q‖ = ‖q‖ := by
  simp [vector,pad,EuclideanSpace.norm_eq,Fintype.sum_sum_type]

theorem restrict_le (q : EuclideanSpace ℝ (D ⊕ Z)) : ‖restrict q‖ ≤ ‖q‖ := by
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq,Fintype.sum_sum_type]
  exact sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))

theorem score (q : EuclideanSpace ℝ (D ⊕ Z)) (x : EuclideanSpace ℝ D) :
    innerSL ℝ q (vector Z x) = innerSL ℝ (restrict q) x := by
  simp [innerSL_apply_apply,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,vector,pad,
    restrict,Fintype.sum_sum_type]

def project (ν : Index (D ⊕ Z) r) : Index D r :=
  ⟨fun i ↦ ν.val (.inl i),by
    have h := ν.property
    rw [Fintype.sum_sum_type] at h
    exact (Nat.le_add_right _ _).trans h⟩

def extend (Z : Type*) [Fintype Z] (ν : Index D r) : Index (D ⊕ Z) r :=
  ⟨Sum.elim ν.val (fun _ ↦ 0),by simpa [Fintype.sum_sum_type] using ν.property⟩

def active (ν : Index (D ⊕ Z) r) := ∏ j : Z, (0:ℝ) ^ ν.val (.inr j)

theorem monomial (ν : Index (D ⊕ Z) r) (x : D → ℝ) :
    mon ν.val (pad Z x) = mon (project ν).val x * active ν := by
  simp [mon,pad,Fintype.prod_sum_type,active,project]

def inflate (Z : Type*) [Fintype Z] (a : Answer D E r) : Answer (D ⊕ Z) E r :=
  (a.1,fun ν ↦ a.2.1 (project ν) * active ν,
    (fun ν ↦ active ν • a.2.2.1 (project ν)), a.2.2.2)

def compress (a : Answer (D ⊕ Z) E r) : Answer D E r :=
  (a.1, fun ν ↦ a.2.1 (extend Z ν), (fun ν ↦ a.2.2.1 (extend Z ν)),a.2.2.2)

theorem inverse (Z : Type*) [Fintype Z] (a : Answer D E r) :
    compress (inflate Z a) = a := by
  have he (l : ℕ) (ν : Index D l) : project (extend Z ν) = ν := rfl
  have ho (l : ℕ) (ν : Index D l) : active (extend Z ν) = 1 := by simp [active,extend]
  simp [inflate,compress,he,ho]

theorem replies (Z : Type*) [Fintype Z] {Q : Type*} (k : T → D → ℝ) (r : ℕ)
    (node : Q → Finset T) (v : T → E) :
    oracle (pad Z ∘ k) r node v = inflate Z ∘ oracle k r node v := by
  funext q
  refine Prod.ext rfl (Prod.ext (funext fun ν ↦ ?_) (Prod.ext (funext fun ν ↦ ?_) rfl))
  · simp only [oracle,Function.comp_apply,inflate,keySum,monomial,← sum_mul]
  · simp only [oracle,Function.comp_apply,inflate,vectorRead,monomial,smul_sum,smul_smul]
    exact sum_congr rfl fun i _ ↦ by rw [mul_comm]

end CertifiedAttention.Padding
