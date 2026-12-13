module

public import CertifiedAttention.Leading
public import CertifiedAttention.VectorOracle

/-!
# Optimal no-read error and worst-case raw cost (Corollary 7)

Any collection of free nodes is allowed between the individual leaves and
all unions of leaves. The information includes the optional value summaries.
The optimal error is the infimum of all uniform guarantees. A decoder may
depend on the query.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.ProductGrid
open Finset Real Oracle Adaptive CertifiedAttention.Lattice

variable {d o a m : ℕ} {E Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β R M ε : ℝ}

def leaf (a : ℕ) (c : Rows d o) :=
  univ.image (fun y ↦ layer d o a (c,y))

theorem leaf_coarse (c : Rows d o) : Coarse (layer d o a) (leaf a c) := by
  intro u x y hx
  obtain ⟨z,_,hz⟩ := mem_image.mp hx
  have he : c = u := congrArg Prod.fst ((layer d o a).injective hz)
  exact mem_image.mpr ⟨y, mem_univ _, by rw [he]⟩

def info (R : ℝ) (node : Q → Finset (Rows d (o*a))) (v : Rows d (o*a) → E) (q : Q) :=
  vectorRead (key R) 1 (node q) v

theorem lift_info (u : E) (hu : ‖u‖ = 1) (node : Q → Finset (Quartet.Full d o m))
    (v : Quartet.Full d o m → ℝ) :
    info (o:=o) (a:=2*m) R node (embed u v) =
      fun q ↦ lift u (Quartet.summaries R node v q) :=
  funext fun _ ↦ lift_read _ _ _ _ hu _

def select (id : Rows d o → Q)
    (data : Q → VectorReply (Fin d) E 1) (c : Rows d o) (j : Option (Fin d)) :=
  (data (id c)).1 (j.elim (zeroIndex _ 1) unitIndex)

theorem extract (R : ℝ) (node : Q → Finset (Rows d (o*a))) (id : Rows d o → Q)
    (hid : ∀ c, node (id c) = leaf a c) (v : Rows d (o*a) → E) :
    select id (info (o:=o) (a:=a) R node v) = observations (o:=o) (a:=a) R v := by
  funext c j
  have hj : Function.Injective (fun y ↦ layer d o a (c,y)) :=
    fun _ _ h ↦ congrArg Prod.snd ((layer d o a).injective h)
  simp only [select,info,hid,leaf,vectorRead, Finset.sum_image hj.injOn, observations,
    Recovery.observe,Recovery.output]
  cases j with
  | none => simp [zeroIndex,Readout.mon,Symmetric.features]
  | some i => simp [coordinate,Symmetric.features,keys]

def errors (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (R M β : ℝ)
    (node : Q → Finset (Rows d (o*a))) := {η : ℝ |
  ∀ q : Fin d → ℝ, R^2 * (∑ j, q j^2) = β^2 →
  ∃ decode : (Q → VectorReply (Fin d) E 1) → E,
  ∀ v : Rows d (o*a) → E, (∀ i, ‖v i‖ ≤ M) →
  ‖Tree.softmax (Symmetric.score (key R) q) v - decode (info (o:=o) (a:=a) R node v)‖ ≤ η}

theorem achievable [NeZero o] [NeZero a] (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R β : ℝ) (hm : 0 ≤ M) (node : Q → Finset (Rows d (o*a))) (id : Rows d o → Q)
    (hid : ∀ c, node (id c) = leaf a c) :
    M * upper a (β/o) ∈ errors (o:=o) (a:=a) E R M β node := by
  intro q hq
  refine ⟨fun data ↦ decode R q a (select id data),fun v hv ↦ ?_⟩
  dsimp only
  rw [extract _ _ _ hid]
  exact zero_read R q hm hq.le v hv

open Quartet in
theorem necessary [NeZero o] [NeZero m] (hr : 0 < R) (hm : 0 ≤ M) (β : ℝ)
    (u : E) (hu : ‖u‖ = 1) (node : Q → Finset (Full d o m))
    (hn : ∀ q, Coarse (layer (d+2) o (2*m)) (node q)) :
    M * Quartet.lower (β/o) ∈ lowerBounds (errors (o:=o) (a:=2*m) E R M β node) := by
  intro η hη
  obtain ⟨dec,hd⟩ := hη _ (norm_query hr β d)
  refine zero_lower (R:=R) hm β u hu node hn (fun a ↦ dec (fun q ↦ lift u (a q))) ?_
  intro v hv
  have h := hd (embed u v) (fun i ↦ by rw [embed_norm u hu]; exact hv i)
  rw [show Symmetric.score (key R) (diagonal d β R) = (score (g:=o*(2*m)) β)
        from funext (Quartet.logits hr β), show Tree.softmax (score β) (embed u v) = _ from
        Oracle.expand (score β) v u] at h
  rw [lift_info u hu] at h
  exact h

open Quartet in
/-- Both sides of the resolution sandwich for a = 2m and dimension d+2. -/
theorem sandwich [NeZero o] [NeZero m] (hr : 0 < R) (hm : 0 < M) (β : ℝ)
    (u : E) (hu : ‖u‖ = 1) (node : Q → Finset (Full d o m))
    (hn : ∀ q, Coarse (layer (d+2) o (2*m)) (node q))
    (id : Rows (d+2) o → Q) (hid : ∀ c, node (id c) = leaf (2*m) c) :
    let R₀ := sInf (errors (o:=o) (a:=2*m) E R M β node)
    Quartet.lower (β/o) ≤ R₀/M ∧ R₀/M ≤ upper (2*m) (β/o) := by
  have ha := achievable E R β hm.le node id hid
  have hl := necessary hr hm.le β u hu node hn
  constructor
  · rw [le_div_iff₀ hm, mul_comm]
    exact le_csInf ⟨_,ha⟩ (fun _ h ↦ hl h)
  · rw [div_le_iff₀ hm, mul_comm (upper _ _)]
    exact csInf_le ⟨_,hl⟩ ha

open Quartet in
theorem vector_raw_lower [NeZero o] [NeZero m] (hr : 0 < R) (hm : 0 ≤ M) (hb : 0 < β)
    (he : 0 < ε) (hH : 2*ε ≤ M * Quartet.lower (β/o)) (u : E) (hu : ‖u‖ = 1)
    (node : Q → Finset (Full d o m)) (hn : ∀ q, Coarse (layer (d+2) o (2*m)) (node q))
    (alg : (Q → VectorReply (Fin (d+2)) E 1) → Strategy (Full d o m) E E)
    (ok : ∀ v, (∀ i, ‖v i‖ ≤ M) →
      ‖Tree.softmax (Symmetric.score (key R) (diagonal d β R)) v -
        run v (alg (info (o:=o) (a:=2*m) R node v))‖ ≤ ε) :
    ∃ v, (∀ i, ‖v i‖ ≤ M) ∧ (Fintype.card (Full d o m):ℝ)*Peak.ψ (β/√2)^2/8 ≤
      (cost v (alg (info (o:=o) (a:=2*m) R node v)):ℝ) := by
  let φ := fun x : ℝ ↦ x • u
  let plain := fun a : Q → Reply (Fin (d+2)) 1 ↦ pull φ (alg (fun q ↦ lift u (a q)))
  have hh (v : Full d o m → ℝ) (hv : ∀ i, |v i| ≤ M) :
      ‖dense (score β) v • u - run v (plain (summaries R node v))‖ ≤ ε := by
    have h := ok (embed u v) (fun i ↦ by rw [embed_norm u hu]; exact hv i)
    rw [show Symmetric.score (key R) (diagonal d β R) = (score (g:=o*(2*m)) β)
          from funext (Quartet.logits hr β), show Tree.softmax (score β) (embed u v) = _ from
          Oracle.expand (score β) v u] at h
    rw [lift_info u hu] at h
    simp only [plain, run_pull]
    exact h
  obtain ⟨v,hv,h⟩ := raw_lower (R:=R) hm hb he hH u hu node hn plain hh
  refine ⟨embed u v,fun i ↦ by rw [embed_norm u hu]; exact hv i,?_⟩
  simp only [plain,cost_pull] at h
  rw [lift_info u hu]
  exact h

end CertifiedAttention.ProductGrid
