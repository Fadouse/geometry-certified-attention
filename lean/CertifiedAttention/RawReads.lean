module

public import CertifiedAttention.Quartet
public import CertifiedAttention.Peak

/-!
# The cost of extra raw reads (Corollary 7)

Every leaf and every union of leaves can be queried for free in advance.
Only subsequent raw value queries are charged. This includes the whole
truncated tree and permits adaptive selection of the rows.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Quartet
open Finset Real Hidden Oracle Adaptive CertifiedAttention.Lattice

variable {d o m : ℕ} {E Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {R M β ε : ℝ}

def input (M : ℝ) : (Group d o m → Bool) → Full d o m → ℝ := assign (enum d o m) (wave M)

theorem size : Fintype.card (Full d o m) = Fintype.card (Group d o m) * 4 := by
  rw [← Fintype.card_congr (enum d o m), Fintype.card_prod]
  simp [Quad,Bits]

theorem bound (hm : 0 ≤ M) (ω : Group d o m → Bool) (x : Full d o m) :
    |input M ω x| ≤ M := by
  simp [input,assign,abs_mul,digit_abs,wave,pattern,parity_abs,abs_of_nonneg hm]

theorem local_raw (M : ℝ) :
    Local (input (d:=d) (o:=o) (m:=m) M) (fun i ↦ ((enum d o m).symm i).1) := by
  intro q ω ω' h
  rw [input,assign,assign,h]

def summaries (R : ℝ) (node : Q → Finset (Full d o m)) (v : Full d o m → ℝ) (q : Q) :=
  read (key R) 1 (node q) v

theorem free (R M : ℝ) (node : Q → Finset (Full d o m))
    (hn : ∀ q, Coarse (layer (d+2) o (2*m)) (node q))
    (ω ω' : Group d o m → Bool) :
    summaries R node (input M ω) = summaries R node (input M ω') := by
  funext q
  exact invisible _ _ _ _ (vanish_one R M) (leaf_coarse (hn q)) ω ω'

variable [NeZero o] [NeZero m]

theorem constant_output (M β : ℝ) (b : Bool) :
    dense (score β) (input (d:=d) (o:=o) (m:=m) M (fun _ ↦ b)) =
      digit b * (M * lower (β/o)) := by
  rw [input,respond _ _ _ (signal_four β M),Adaptive.response, ← sum_mul, normalized,one_mul]

/-- Every zero-read guarantee dominates the quartet signal. -/
theorem zero_lower (hm : 0 ≤ M) (β : ℝ) (u : E) (hu : ‖u‖ = 1)
    (node : Q → Finset (Full d o m)) (hn : ∀ q, Coarse (layer (d+2) o (2*m)) (node q))
    (decode : (Q → Reply (Fin (d+2)) 1) → E)
    (ok : ∀ v, (∀ i, |v i| ≤ M) →
      ‖dense (score β) v • u - decode (summaries R node v)‖ ≤ ε) :
    M * lower (β/o) ≤ ε := by
  have hp := ok _ (bound hm (fun _ ↦ true))
  have hn' := ok _ (bound hm (fun _ ↦ false))
  rw [free R M node hn _ (fun _ ↦ false)] at hp
  have h := two_worlds hu hp hn'
  simp only [constant_output,digit,ite_true,Bool.false_eq_true,ite_false] at h
  linarith [le_abs_self (1 * (M * lower (β/o)) - -1 * (M * lower (β/o)))]

/-- The all-positive assignment is already an expensive input. -/
theorem raw_lower (hm : 0 ≤ M) (hb : 0 < β) (he : 0 < ε) (hH : 2*ε ≤ M * lower (β/o))
    (u : E) (hu : ‖u‖ = 1)
    (node : Q → Finset (Full d o m)) (hn : ∀ q, Coarse (layer (d+2) o (2*m)) (node q))
    (alg : (Q → Reply (Fin (d+2)) 1) → Strategy (Full d o m) ℝ E)
    (ok : ∀ v, (∀ i, |v i| ≤ M) →
      ‖dense (score β) v • u - run v (alg (summaries R node v))‖ ≤ ε) :
    ∃ v, (∀ i, |v i| ≤ M) ∧ (Fintype.card (Full d o m):ℝ)*Peak.ψ (β/√2)^2/8 ≤
      (cost v (alg (summaries R node v)):ℝ) := by
  let v := input (d:=d) (o:=o) (m:=m) M (plus _)
  refine ⟨v,bound hm _,?_⟩
  have hp : 0 < β/√2 := by positivity
  have hc := forced (enum d o m) (wave M) (score β) (input M) _ (local_raw M)
    (alg (summaries R node v)) u hu (signal_four β M)
    (pow_pos (Peak.pos hp) 2) (Peak.diagonal hp) he hH
    (fun ω ↦ by
      have h := ok _ (bound hm ω)
      rw [free R M node hn _ (plus _)] at h
      exact h)
  refine le_trans (le_of_eq ?_) hc
  rw [size,Nat.cast_mul]
  norm_num
  ring

end CertifiedAttention.Quartet
