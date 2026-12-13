module

public import CertifiedAttention.Adaptive
public import CertifiedAttention.Readout

/-!
# The moment oracle on signed families

All keys, locations, node sizes and key-only statistics may be public. We
give the decoder the unnormalized scalar mixed moments, the sum of squares
and the exact radius. These determine the vector observations on a fixed
unit output direction. Singletons include the raw value.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Oracle
open Finset Real Readout Hidden Adaptive

variable {T D C J Q : Type*} [Fintype D] [Fintype T] [Fintype C] [Fintype J]

abbrev Index (D : Type*) [Fintype D] (r : ℕ) := {ν : D → ℕ // (∑ i, ν i) ≤ r}
abbrev Reply (D : Type*) [Fintype D] (r : ℕ) := (Index D r → ℝ) × ℝ × ℝ

def average (P : Finset T) (v : T → ℝ) := (∑ t ∈ P, v t) / P.card
def radius (P : Finset T) (v : T → ℝ) :=
  sSup ((fun t ↦ |v t - average P v|) '' (P : Set T))

def read (k : T → D → ℝ) (r : ℕ) (P : Finset T) (v : T → ℝ) : Reply D r :=
  (fun ν ↦ ∑ i ∈ P, v i * mon ν.val (k i), ∑ i ∈ P, v i ^ 2, radius P v)

def zeroIndex (D : Type*) [Fintype D] (r : ℕ) : Index D r := ⟨0,by simp⟩

omit [Fintype T] in
theorem raw (k : T → D → ℝ) (r : ℕ) (v : T → ℝ) (i : T) [DecidableEq T] :
    (read k r {i} v).1 (zeroIndex D r) = v i := by
  simp [read,zeroIndex,mon]

omit [Fintype T] in
theorem same (k : T → D → ℝ) (r : ℕ) (P : Finset T) {v w : T → ℝ}
    (h : ∀ i ∈ P, v i = w i) : read k r P v = read k r P w := by
  have hm : average P v = average P w := by rw [average, average, sum_congr rfl h]
  refine Prod.ext (funext fun ν ↦ sum_congr rfl fun i hi ↦ by rw [h i hi])
    (Prod.ext (sum_congr rfl fun i hi ↦ by rw [h i hi]) ?_)
  change radius P v = radius P w
  unfold radius
  rw [hm]
  exact congrArg sSup (Set.image_congr fun i hi ↦ by rw [h i hi])

variable (e : C × J ≃ T) (f : C → J → ℝ) (k : T → D → ℝ) (r : ℕ)

def assign (ω : C → Bool) (i : T) :=
  digit (ω (e.symm i).1) * f (e.symm i).1 (e.symm i).2

def Coarse (P : Finset T) := ∀ c i j, e (c,i) ∈ P → e (c,j) ∈ P

def Nested (P : Finset T) :=
  Coarse e P ∨ ∃ c, ∀ i ∈ P, (e.symm i).1 = c

def Vanish := ∀ c ν, (∑ i, ν i) ≤ r → ∑ j, f c j * mon ν (k (e (c,j))) = 0

omit [Fintype C] [Fintype T] [Fintype J] in
theorem assigned (ω : C → Bool) (c : C) (j : J) :
    assign e f ω (e (c,j)) = digit (ω c) * f c j := by simp [assign]

omit [Fintype C] [Fintype T] [Fintype J] in
theorem absolute (ω ω' : C → Bool) (i : T) :
    |assign e f ω i| = |assign e f ω' i| := by
  have h (b : Bool) : |digit b| = 1 := by cases b <;> simp [digit]
  simp only [assign, abs_mul, h]

theorem coarse_moment (hv : Vanish e f k r) {P : Finset T} (hP : Coarse e P)
    (ω : C → Bool) (ν : Index D r) :
    ∑ t ∈ P, assign e f ω t * mon ν.val (k t) = 0 := by
  classical
  have h : ∀ g : T → ℝ, ∑ t ∈ P, g t = ∑ t, (if t ∈ P then g t else 0) :=
    fun _ ↦ by rw [← sum_filter, show univ.filter (fun t ↦ t ∈ P) = P by ext; simp]
  rw [h, ← e.sum_comp, Fintype.sum_prod_type]
  refine sum_eq_zero fun c _ ↦ ?_
  by_cases hc : ∃ j, e (c,j) ∈ P
  · obtain ⟨j,hj⟩ := hc
    simp only [ite_eq_left (hP c j _ hj), assigned, mul_assoc, ← mul_sum, hv c _ ν.property,
      mul_zero]
  · push Not at hc
    simp [hc]

theorem coarse_zero (hv : Vanish e f k r) {P : Finset T} (hP : Coarse e P)
    (ω : C → Bool) : average P (assign e f ω) = 0 := by
  have h := coarse_moment e f k r hv hP ω (zeroIndex D r)
  simp [mon,zeroIndex] at h
  simp [average,h]

theorem invisible (hv : Vanish e f k r) {P : Finset T} (hP : Coarse e P)
    (ω ω' : C → Bool) : read k r P (assign e f ω) = read k r P (assign e f ω') := by
  have h (i : T) : assign e f ω i ^ 2 = assign e f ω' i ^ 2 := by
    rw [← sq_abs, absolute e f ω ω', sq_abs]
  have hr : radius P (assign e f ω) = radius P (assign e f ω') := by
    simp only [radius, coarse_zero e f k r hv hP, sub_zero, absolute e f ω ω']
  simp only [read, coarse_moment e f k r hv hP, h, hr]

/-- The mark is selected from the public partition, before seeing any values. -/
theorem locality [Nonempty C] (hv : Vanish e f k r) (node : Q → Finset T)
    (hp : ∀ q, Nested e (node q)) :
    ∃ mark : Q → C, Local (fun ω q ↦ read k r (node q) (assign e f ω)) mark := by
  have h (q : Q) : ∃ c, ∀ ω ω' : C → Bool, ω c = ω' c →
      read k r (node q) (assign e f ω) = read k r (node q) (assign e f ω') := by
    rcases hp q with h | ⟨c,hc⟩
    · exact ⟨Classical.arbitrary C,fun ω ω' _ ↦ invisible e f k r hv h ω ω'⟩
    refine ⟨c,fun ω ω' hω ↦ same _ _ _ fun i hi ↦ ?_⟩
    rw [assign, assign, hc i hi, hω]
  exact Classical.axiomOfChoice h

end CertifiedAttention.Oracle
