module

public import CertifiedAttention.Tiled

/-!
# Fixed-query recovery from the actual first-order node replies

The leaf feature observations suffice to reconstruct every ancestor's
mixed moments. The rest of every node reply is invariant under sign
reversal. Thus the tiled minimax formula applies to the same information
as the adaptive raw-read theorem.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.NodeRisk
open Finset Real Recovery Oracle Tiled ProductGrid CertifiedAttention.Lattice
open CertifiedAttention.Symmetric

variable {d o a : ℕ} {E Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem feature_index (ν : Index (Fin d) 1) :
    ∃ j : Option (Fin d), ∀ k : Fin d → ℝ, Readout.mon ν.val k = j.elim 1 k := by
  by_cases h : ∃ i, 0 < ν.val i
  · obtain ⟨i,hi⟩ := h
    have hle := ν.property
    have h₁ : ν.val i = 1 := by
      have h := single_le_sum (f:=ν.val) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
      omega
    have hj : ν = unitIndex i := by
      apply Subtype.ext
      funext j
      by_cases he : j = i
      · simp [unitIndex,he,h₁]
      have hh := sum_le_sum_of_subset (f:=ν.val) (subset_univ ({j,i} : Finset (Fin d)))
      rw [sum_insert (by simp [he]),sum_singleton,h₁] at hh
      simp [unitIndex,he]
      omega
    exact ⟨some i,fun k ↦ by rw [hj, coordinate]; rfl⟩
  · push Not at h
    have hz : ν.val = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero (h i)
    exact ⟨none,fun k ↦ by simp [Readout.mon,hz]⟩

def F (R : ℝ) (c : Rows d o) := features (keys (a:=a) R c)

theorem leaf_output (R : ℝ) (v : Rows d (o*a) → E) (c : Rows d o) (i : Option (Fin d)) :
    observe (columns (F (a:=a) R)) (v ∘ layer d o a) (c,i) =
      observations (a:=a) R v c i := by
  rw [observe,output,Fintype.sum_prod_type,sum_eq_single c]
  · simp [columns,F,observations,observe,output]
  · intro l _ h; simp [columns,Ne.symm h]
  · simp

open Classical in
def merge (P : Finset (Rows d (o*a))) (y : Rows d o × Option (Fin d) → E)
    (ν : Index (Fin d) 1) :=
  ∑ c, if ∃ i, layer d o a (c,i) ∈ P then y (c,(feature_index ν).choose) else 0

theorem rebuild (R : ℝ) (v : Rows d (o*a) → E)
    (P : Finset (Rows d (o*a))) (hp : Coarse (layer d o a) P) :
    merge (a:=a) P (observe (columns (F (a:=a) R)) (v ∘ layer d o a)) =
      (vectorRead (key R) 1 P v).1 := by
  classical
  funext ν
  have h : ∀ g : Rows d (o*a) → E, ∑ t ∈ P, g t = ∑ t, (if t ∈ P then g t else 0) :=
    fun _ ↦ by rw [← sum_filter, show univ.filter (fun t ↦ t ∈ P) = P by ext; simp]
  simp only [merge,vectorRead,h]
  rw [← (layer d o a).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ ↦ ?_
  by_cases hc : ∃ i, layer d o a (c,i) ∈ P
  · rw [ite_eq_left hc,leaf_output,observations,observe,output]
    obtain ⟨i,hi⟩ := hc
    refine sum_congr rfl fun j _ ↦ ?_
    rw [ite_eq_left (hp c i j hi),(feature_index ν).choose_spec]
    cases (feature_index ν).choose <;> rfl
  · rw [ite_eq_right hc]
    push Not at hc
    simp [hc]

theorem side_even (R : ℝ) (P : Finset (Rows d (o*a))) (v : Rows d (o*a) → E) :
    (vectorRead (key R) 1 P (-v)).2 = (vectorRead (key R) 1 P v).2 := by
  have hc : centre P (-v) = -centre P v := by simp [centre]
  have hn (i : Rows d (o*a)) : ‖(-v) i - centre P (-v)‖ = ‖v i - centre P v‖ := by
    rw [Pi.neg_apply,hc,neg_sub_neg,norm_sub_rev]
  simp only [vectorRead,hn]
  simp

theorem regroup (R : ℝ) (q : Fin d → ℝ) (v : Rows d (o*a) → E) :
    output (prob (fun i ↦ logits R q i.1 i.2)) (v ∘ layer d o a) =
      Tree.softmax (score (key R) q) v := by
  have h : (fun i ↦ logits R q i.1 i.2) = score (key R) q ∘ layer d o a := rfl
  rw [h,output,Tree.softmax,← (layer d o a).sum_comp (fun t ↦ exp (score (key R) q t)),
    ← (layer d o a).sum_comp (fun t ↦ exp (score (key R) q t) • v t)]
  simp only [prob,mass,Function.comp_apply,div_eq_inv_mul,mul_smul,← smul_sum]


def fixedErrors (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R M : ℝ) (q : Fin d → ℝ) (node : Q → Finset (Rows d (o*a))) := {η : ℝ |
  ∃ decode : (Q → VectorReply (Fin d) E 1) → E,
  ∀ v : Rows d (o*a) → E, (∀ i, ‖v i‖ ≤ M) →
  ‖Tree.softmax (score (key R) q) v - decode (info (o:=o) (a:=a) R node v)‖ ≤ η}

/-- Exact fixed-query risk on a truncated tree with all optional statistics.
Every leaf must be supplied. Any collection of unions of leaves is allowed. -/
theorem fixed_query [NeZero o] [NeZero a] {R M t : ℝ} (hM : 0 ≤ M) (e : E) (he : ‖e‖ = 1)
    (q : Fin d → ℝ) (node : Q → Finset (Rows d (o*a)))
    (hn : ∀ j, Coarse (layer d o a) (node j))
    (id : Rows d o → Q) (hid : ∀ c, node (id c) = leaf a c)
    (ht : Median (T:=Rows d a) (Grid.score (weights R q o a)) t) :
    IsLeast (fixedErrors (o:=o) (a:=a) E R M q node)
      (M * risk (T:=Rows d a) (Grid.score (weights R q o a)) t) := by
  let L := layer d o a
  let side := fun w : Rows d o × Rows d a → E ↦ fun j ↦
    (vectorRead (key R) 1 (node j) (w ∘ L.symm)).2
  have even (w) : side (-w) = side w := funext fun j ↦ side_even R _ (w ∘ L.symm)
  have h := grid_minimax R q hM e he side even ht
  constructor
  · obtain ⟨D,hD⟩ := h.1
    refine ⟨fun b ↦ D (fun y ↦ select id b y.1 y.2) (fun j ↦ (b j).2), fun v hv ↦ ?_⟩
    have hobs : observe (columns (F (a:=a) R)) (v ∘ L) =
        fun y ↦ select id (info (o:=o) (a:=a) R node v) y.1 y.2 := by
      rw [extract _ _ _ hid]
      exact funext fun ⟨c,i⟩ ↦ leaf_output R v c i
    have hside : side (v ∘ L) = fun j ↦ (info (o:=o) (a:=a) R node v j).2 := by
      simp [side,info,Function.comp_assoc]
    have hu := hD (v ∘ L) (fun i ↦ hv (L i))
    change ‖output (prob (fun i ↦ logits R q i.1 i.2)) (v ∘ layer d o a) -
      D (observe (columns (F (a:=a) R)) (v ∘ L)) (side (v ∘ L))‖ ≤ _ at hu
    rw [regroup,hobs,hside] at hu
    exact hu
  · rintro η ⟨D,hD⟩
    apply h.2
    refine ⟨fun y s ↦ D fun j ↦ (merge (o:=o) (a:=a) (node j) y,s j), fun w hw ↦ ?_⟩
    let v := w ∘ L.symm
    have heq : w = v ∘ layer d o a := by simp [v,L,Function.comp_assoc]
    have hin : (fun j ↦ (merge (o:=o) (a:=a) (node j)
        (observe (columns (F (a:=a) R)) w),(side w) j)) = info (o:=o) (a:=a) R node v := by
      funext j
      refine Prod.ext ?_ rfl
      change merge (o:=o) (a:=a) (node j) (observe (columns (F (a:=a) R)) w) = _
      rw [heq]
      exact rebuild R v _ (hn j)
    have hout : output (prob (fun i ↦ logits R q i.1 i.2)) w =
        Tree.softmax (score (key R) q) v := by
      rw [heq,regroup]
    dsimp only
    rw [hout]
    change ‖Tree.softmax (score (key R) q) v - D (fun j ↦ (merge (o:=o) (a:=a)
      (node j) (observe (columns (F (a:=a) R)) w),(side w) j))‖ ≤ _
    rw [hin]
    exact hD _ (fun i ↦ hw (L.symm i))

/-- A lossless reduction of the zero-read test to one leaf. -/
theorem zero_read_iff [NeZero o] [NeZero a] {R M β ε : ℝ}
    (hM : 0 ≤ M) (e : E) (he : ‖e‖ = 1)
    (node : Q → Finset (Rows d (o*a))) (hn : ∀ j, Coarse (layer d o a) (node j))
    (id : Rows d o → Q) (hid : ∀ c, node (id c) = leaf a c) :
    ε ∈ errors (o:=o) (a:=a) E R M β node ↔
      ∀ q : Fin d → ℝ, R^2 * (∑ j, q j^2) = β^2 →
      ∀ t, Median (T:=Rows d a) (Grid.score (weights R q o a)) t →
        M * risk (T:=Rows d a) (Grid.score (weights R q o a)) t ≤ ε := by
  constructor
  · intro ok q hq t ht
    exact (fixed_query hM e he q node hn id hid ht).2 (ok q hq)
  · intro ok q hq
    obtain ⟨t,ht⟩ := exists_median (T:=Rows d a) (Grid.score (weights R q o a))
    obtain ⟨D,hD⟩ := (fixed_query hM e he q node hn id hid ht).1
    exact ⟨D,fun v hv ↦ (hD v hv).trans (ok q hq t ht)⟩

end CertifiedAttention.NodeRisk
