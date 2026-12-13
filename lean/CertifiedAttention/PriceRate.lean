module

public import CertifiedAttention.PriceLower

/-!
# Sharp cost for any price ratio and any number of zero-padded axes

One statement covers both types of values (a = 0 or 1) and both confidence
models. Prices, tolerances, vector codomain and padding are quantified
after the constants. The upper and lower sides use the same charged oracle.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Price
open Finset Real Adaptive Program RegularGrid Padding
open CertifiedAttention.Lattice CertifiedAttention.Random

variable {Q A B X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d z g s a r G : ℕ} {ε δ M L R β W price : ℝ} {rand : Bool}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem keep_fee (f : A → B) (D : Strategy Q B E) (o : Q → A) (fee : Q → ℝ) :
    spend fee o (Program.simulate (fun _ ↦ f) id D) = spend fee (f ∘ o) D := by
  induction D with
  | stop y => rfl
  | ask q next ih =>
    simp only [spend,Program.simulate,queries,List.map_cons,List.sum_cons,Function.comp_apply]
    exact congrArg (fee q + ·) (ih (f (o q)))

omit [InnerProductSpace ℝ E] in
theorem transfer (f : A → B) {o : X → Q → A} {o' : X → Q → B} {V : X → Prop}
    {z z' : X → E} {fee : Q → ℝ}
    (ho : ∀ v, f ∘ o v = o' v) (hz : z = z')
    (h : attainable rand o' fee V z' ε δ W) :
    attainable rand o fee V z ε δ W := by
  subst z'
  let adapt := fun D : Strategy Q B E ↦ Program.simulate (fun _ ↦ f) id D
  have h₁ (v : X) (D) : spend fee (o v) (adapt D) = spend fee (o' v) D := by
    rw [← ho, ← keep_fee]
  have h₂ (v : X) (D) : run (o v) (adapt D) = run (o' v) D := by
    rw [← ho]
    exact (simulation (fun _ ↦ f) id D _).1
  cases rand with
  | false =>
    obtain ⟨D,hD⟩ := h
    refine ⟨adapt D,fun v hv ↦ ?_⟩
    rw [h₁,h₂]
    exact hD v hv
  | true =>
    obtain ⟨Ω,m,μ,hμ,D,hD⟩ := h
    refine ⟨Ω,m,μ,hμ,fun i ↦ adapt (D i),fun v hv ↦ ?_⟩
    simp only [works,h₁,h₂]
    exact hD v hv

def budgets (z : ℕ) (rand : Bool) (V : (Rows d g → E) → Prop) (r : ℕ)
    (price R β ε δ W : ℝ) :=
  ∀ q : Ambient.Query d z, R*‖q‖ = β →
    attainable rand (Ambient.data z r R) (fee price) V (Ambient.targetValue R q) ε δ W

theorem project (hR : 0 < R) (hb : 0 < β)
    (h : budgets z rand (values (E:=E) (d:=d+1) (g:=g) a M L R) r price R β ε δ W) :
    feasible rand r a price M L R β ε δ W d g E := by
  let q := Game.axis d R β
  refine transfer (inflate (Fin z)) (fun v ↦ (Ambient.data_expand z r R v).symm)
    (funext fun v ↦ (Ambient.target_proj (vector (Fin z) q) v).symm)
    (h _ (by rw [vector_norm]; exact Game.axis_norm d hR hb))

theorem lift (V : (Rows d g → E) → Prop) (hr : 0 ≤ R)
    (h : ∀ q : Game.Query d, R*‖q‖ ≤ β →
      attainable rand (Game.data r R) (fee price) V (Game.targetValue R q) ε δ W) :
    budgets z rand V r price R β ε δ W := by
  intro q hq
  refine transfer compress ?_ (funext fun v ↦ Ambient.target_proj q v)
    (h _ ((mul_le_mul_of_nonneg_left (restrict_le q) hr).trans_eq hq))
  intro v
  funext i
  rw [Function.comp_apply,Ambient.data_expand,Function.comp_apply,Padding.inverse]

theorem matching (d r a : ℕ) (rand : Bool) (ha : a ≤ 1)
    (hm : 0 < M) (hl : 0 < L) (hr : 0 < R) (hb : 0 < β) (hδ : 0 < δ) (hd : δ < 1/2) :
    ∃ c C ε₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε₀ ∧
      ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : E), ‖u‖ = 1 →
      ∀ (z G : ℕ) (price ε : ℝ), 1 ≤ price → 0 < ε → ε < ε₀ →
        let V := values (d:=d+1) (g:=2^G) (E:=E) a M L R
        let ok := budgets z rand V r price R β ε δ
        let f := expense (d+1) r a G rand price ε
        ok (C*f) ∧ ∀ W, ok W → c*f ≤ W := by
  let K := lower d r a rand M L R β δ
  have hk : 1 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hk' : 0 < K := by linarith
  have hh : 0 < upper (d+1) r rand M L R β δ := by
    have hv := vol_pos (d+1) 1
    unfold upper inflateCost
    positivity
  have hn := need_pos d r a rand hm hl hr hb hd
  refine ⟨K⁻¹,_,min 1 (min M (need d r a rand M L R β δ)),inv_pos.mpr hk',hh,
    by positivity,?_⟩
  intro Y _ _ u hu z G price ε hp he h
  obtain ⟨he',h'⟩ := lt_min_iff.mp h
  obtain ⟨heM,hec⟩ := lt_min_iff.mp h'
  refine ⟨lift _ hr.le (fun q hq ↦ upper_bound rand r G q (Nat.succ_pos d) ha hr.le hb.le
    hm.le hl.le hq hp he he' hδ),fun W hW ↦ ?_⟩
  rw [inv_mul_le_iff₀ hk']
  exact lower_bound u hu ha hm hl hr hb hd hp he he' heM hec (project hr hb hW)

end CertifiedAttention.Price
