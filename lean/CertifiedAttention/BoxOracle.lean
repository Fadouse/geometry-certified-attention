module

public import CertifiedAttention.BoxSmooth

/-!
# Charges on the actual two-resolution family

A singleton fixes one sign. A finer node can expose every sign with its
coarse address. A union of whole coarse cubes exposes none, even when
second value moments and radii are returned. The oracle uses vector values.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Boxes
open Finset Real Hidden Oracle Strips Program Price Adaptive MeasureTheory
open CertifiedAttention.Lattice CertifiedAttention.Random

variable {d s o l m r : ℕ} {Q E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R β A H ε W δ price : ℝ} {f : Rest d s m → ℝ}

def charge {T : Type*} (node : Q → Finset T) (price : ℝ) (q : Q) :=
  if (node q).card ≤ 1 then (1:ℝ) else price

def density (d l : ℕ) (price : ℝ) :=
  max 1 ((Fintype.card (Rows (d+1) l):ℝ)/price)

def data (node : Q → Finset (Full d s o (l*m))) (r : ℕ) (R A : ℝ)
    (f : Rest d s m → ℝ) (u : E) (w : Group d o l → Bool) :=
  oracle (key R) r node (embed u (assign (grid d s o l m) (pattern A f) w))

theorem cover (node : Q → Finset (Full d s o (l*m))) (u : E) (hu : ‖u‖ = 1)
    (hp : ∀ q, Nested (enum d s o (l*m)) (node q)) (hr : r < s) (hprice : 0 < price) :
    covers (data node r R A f u) (charge node price) (density d l price) := by
  let e := grid d s o l m
  let name := fun i ↦ (e.symm i).1
  have sameRows (q : Q) (w v : Group d o l → Bool) (he : ∀ i ∈ node q, w (name i) = v (name i)) :
      data node r R A f u w q = data node r R A f u v q := by
    have h := Oracle.same (key R) r (node q) (v:=assign e (pattern A f) w)
      (w:=assign e (pattern A f) v) (fun i hi ↦ by
        unfold assign
        rw [show w (e.symm i).1 = v (e.symm i).1 from he i hi])
    simp only [data,oracle,lift_read _ _ _ u hu]
    rw [show read _ _ _ _ = read _ _ _ _ from h]
  intro q
  rw [charge]
  split
  next ht =>
    refine ⟨(node q).image name,?_,fun w v hw ↦ sameRows q w v
      (fun i hi ↦ hw _ (mem_image_of_mem name hi))⟩
    rw [mul_one]
    apply le_trans _ (le_max_left _ _)
    exact_mod_cast card_image_le.trans ht
  next =>
    rcases hp q with h | ⟨c,hc⟩
    · have hcoarse : Coarse e (node q) := by
        intro c i j hi
        exact h c.1 (unpack d s o l m (c,i)).2 (unpack d s o l m (c,j)).2 hi
      refine ⟨∅,?_,fun w v _ ↦ ?_⟩
      · rw [card_empty,Nat.cast_zero]
        unfold density
        positivity
      · simp only [data,oracle,lift_read _ _ _ u hu]
        rw [invisible e (pattern A f) (key R) r (annihilate A R f hr) hcoarse w v]
    · let S := univ.image (fun z : Rows (d+1) l ↦ (c,z))
      refine ⟨S,?_,fun w v hw ↦ sameRows q w v (fun i hi ↦ hw _ ?_)⟩
      · have hs : S.card ≤ Fintype.card (Rows (d+1) l) := card_image_le.trans_eq card_univ
        exact (Nat.cast_le.mpr hs).trans ((div_le_iff₀ hprice).mp (le_max_right _ _))
      · obtain ⟨p,rfl⟩ := e.surjective i
        have hpc := (cube p).symm.trans (hc _ hi)
        change (e.symm (e p)).1 ∈ S
        rw [Equiv.symm_apply_apply]
        exact mem_image.mpr ⟨p.1.2,mem_univ _,by rw [← hpc]⟩

variable [NeZero o] [NeZero l] [NeZero m]
    (node : Q → Finset (Full d s o (l*m))) (u : E) (hu : ‖u‖ = 1)
    (hp : ∀ q, Nested (enum d s o (l*m)) (node q)) (hr : r < s) (hprice : 0 < price)
    (hb : 0 < β) (he : 0 < ε)
    (hs : Signal (grid d s o l m) (pattern A f) (score β) H)

def target (β A : ℝ) (f : Rest d s m → ℝ) (u : E) (w : Group d o l → Bool) :=
  Tree.softmax (score β) (embed u (assign (grid d s o l m) (pattern A f) w))

include hs in
omit [NeZero o] [NeZero l] [NeZero m] in
theorem target_eq (w : Group d o l → Bool) :
    target β A f u w = Adaptive.response (Oracle.weight (grid d s o l m) (score β)) H w • u := by
  unfold target embed
  rw [Oracle.expand,respond _ _ _ hs]

include hu hp hr hprice hb he hs in
theorem lower (D : Strategy Q (Answer (Fin (d+1)) E r) E) (hH : 2*ε ≤ H)
    (ok : ∀ w, ‖target β A f u w - run (data node r R A f u w) D‖ ≤ ε) :
    Peak.ψ β * Fintype.card (Group d o l) / 2 ≤
      density d l price * spend (charge node price) (data node r R A f u (plus _)) D := by
  let e := grid d s o l m
  have hψ := Peak.pos hb
  have hcap := cap e (score β) hψ (Peak.axial hb)
  have h := deterministic _ _ (cover node u hu hp hr hprice (R:=R) (A:=A) (f:=f)) D _
    u hu (Oracle.normalized e (score β)) (by positivity) hcap he hH (fun w ↦ by
      have h := ok w
      rw [target_eq u hs] at h
      exact h)
  exact le_trans (le_of_eq (by field_simp)) h

include hu hp hr hprice hb he hs in
theorem random_lower {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : Ω → Strategy Q (Answer (Fin (d+1)) E r) E) (hd : δ < 1/2) (hW : 0 ≤ W)
    (hH : 16*(Fintype.card (Group d o l):ℝ)*(2*ε)^2 ≤ H^2)
    (ok : ∀ w, works μ D (data node r R A f u w) (charge node price) (target β A f u w) ε δ W) :
    Peak.ψ β * Fintype.card (Group d o l) / 2 ≤
      (repetitions δ:ℝ)*(density d l price*W) := by
  let e := grid d s o l m
  have hψ := Peak.pos hb
  have hcap := cap e (score β) hψ (Peak.axial hb)
  have h := randomized μ _ _ (cover node u hu hp hr hprice (R:=R) (A:=A) (f:=f))
    (by unfold density; positivity) hW D _ u hu (Oracle.normalized e (score β))
    (by positivity) hcap he hd hH (fun w ↦ by
      have h := ok w
      rw [target_eq u hs] at h
      exact h)
  exact le_trans (le_of_eq (by field_simp)) h

end CertifiedAttention.Boxes
