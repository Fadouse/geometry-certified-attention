module

public import CertifiedAttention.Mass

/-!
# Vector summaries and restriction to a single output direction

The second moment is represented by its bilinear evaluations. On a line,
all three fields of the vector reply are determined by the scalar reply,
including the exact Euclidean radius. Pullback preserves adaptive cost.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Oracle
open Finset Real Adaptive Readout

variable {D T E Q A B : Type*} [Fintype D] [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev VectorReply (D E : Type*) [Fintype D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℕ) := (Index D r → E) × ((E →L[ℝ] ℝ) → (E →L[ℝ] ℝ) → ℝ) × ℝ

def centre (P : Finset T) (v : T → E) := (P.card:ℝ)⁻¹ • ∑ i ∈ P, v i

def vectorRead (k : T → D → ℝ) (r : ℕ) (P : Finset T) (v : T → E) : VectorReply D E r :=
  (fun ν ↦ ∑ i ∈ P, mon ν.val (k i) • v i,
    (fun f g ↦ ∑ i ∈ P, f (v i) * g (v i)),
    sSup ((fun i ↦ ‖v i - centre P v‖) '' (P : Set T)))

def lift {r : ℕ} (u : E) (a : Reply D r) : VectorReply D E r :=
  (fun ν ↦ a.1 ν • u, (fun f g ↦ a.2.1 * (f u * g u)), a.2.2)

def embed (u : E) (v : T → ℝ) (i : T) := v i • u

theorem embed_norm (u : E) (hu : ‖u‖ = 1) (v : T → ℝ) (i : T) :
    ‖embed u v i‖ = |v i| := by simp [embed,norm_smul,hu]

theorem embed_distance (u : E) (hu : ‖u‖ = 1) (v : T → ℝ) (i j : T) :
    ‖embed u v i - embed u v j‖ = |v i - v j| := by
  rw [embed, embed, ← sub_smul, norm_smul, hu, mul_one, Real.norm_eq_abs]

theorem lift_read (k : T → D → ℝ) (r : ℕ) (P : Finset T) (u : E) (hu : ‖u‖ = 1)
    (v : T → ℝ) :
    vectorRead k r P (embed u v) = lift u (read k r P v) := by
  have hc : centre P (embed u v) = average P v • u := by
    simp only [embed,centre,average,← sum_smul,smul_smul,div_eq_inv_mul]
  refine Prod.ext (funext fun ν ↦ ?_) (Prod.ext (funext fun f ↦ funext fun g ↦ ?_) ?_)
  · simp only [vectorRead,lift,read,embed,smul_smul,sum_smul]
    exact sum_congr rfl fun i _ ↦ by rw [mul_comm]
  · simp only [vectorRead,lift,read,embed,map_smul,smul_eq_mul,sum_mul]
    exact sum_congr rfl fun i _ ↦ by ring
  · simp only [vectorRead,lift,read,radius,hc,embed,← sub_smul,norm_smul,
      Real.norm_eq_abs,hu,mul_one]

def pull (φ : A → B) : Strategy Q B E → Strategy Q A E
  | .stop x => .stop x
  | .ask q next => .ask q fun a ↦ pull φ (next (φ a))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem run_pull (φ : A → B) (alg : Strategy Q B E) (o : Q → A) :
    run o (pull φ alg) = run (φ ∘ o) alg := by
  induction alg with
  | stop => rfl
  | ask q next ih => simp only [pull,run,Function.comp_apply,ih]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem cost_pull (φ : A → B) (alg : Strategy Q B E) (o : Q → A) :
    cost o (pull φ alg) = cost (φ ∘ o) alg := by
  unfold cost
  induction alg with
  | stop => rfl
  | ask q next ih => simp only [pull, queries, Function.comp_apply,List.length_cons,ih]

def unitIndex [DecidableEq D] (j : D) : Index D 1 :=
  ⟨fun i ↦ if i = j then 1 else 0,by simp⟩

theorem coordinate [DecidableEq D] (j : D) (x : D → ℝ) :
    mon (unitIndex j).val x = x j := by
  classical
  rw [mon,prod_eq_single j]
  · simp [unitIndex]
  · intro b _ h; simp [unitIndex,h]
  · simp

end CertifiedAttention.Oracle
