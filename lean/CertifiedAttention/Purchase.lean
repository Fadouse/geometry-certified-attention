module

public import CertifiedAttention.BoxOracle
public import CertifiedAttention.Coding

/-!
# Paying for batches and for uniform residual draws

A computation is witnessed by an actual oracle decision tree. A second
batch may use the first result. Its charge adds to that of the first.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Price
open Finset Adaptive Program MeasureTheory Block CertifiedAttention.Random

variable {Q A X Y Z I : Type*} {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {T : Type} [Fintype T] [Nonempty T]
  {o : X → Q → A} {fee : Q → ℝ} {W B C ε δ : ℝ}

def buys (o : X → Q → A) (fee : Q → ℝ) (g : X → Y) (W : ℝ) :=
  ∃ D : Strategy Q A Y, ∀ x, run (o x) D = g x ∧ spend fee (o x) D ≤ W

theorem free (y : Y) : buys o fee (fun _ ↦ y) 0 :=
  ⟨.stop y,by simp [run,spend,queries]⟩

theorem batch_le [Fintype I] (q : I → Q) (g : (I → A) → Y) (h : ∀ i, fee (q i) ≤ C) :
    buys o fee (fun x ↦ g (o x ∘ q)) (Fintype.card I * C) := by
  have ordered (n : ℕ) (a : Fin n → Q) (b : (Fin n → A) → Y) (ha : ∀ j, fee (a j) ≤ C) :
      ∃ D : Strategy Q A Y, ∀ u, run u D = b (u ∘ a) ∧ spend fee u D ≤ n*C := by
    induction n with
    | zero =>
      refine ⟨.stop (b Fin.elim0),fun u ↦ ⟨congrArg b (Subsingleton.elim _ _),?_⟩⟩
      simp [spend,queries]
    | succ n ih =>
      choose next hnext using fun v ↦ ih (fun j ↦ a j.succ)
        (fun ans ↦ b (Fin.cons v ans)) (fun j ↦ ha j.succ)
      refine ⟨.ask (a 0) next,fun u ↦ ?_⟩
      obtain ⟨hr,hc⟩ := hnext (u (a 0)) u
      refine ⟨?_,?_⟩
      · rw [run,hr]
        congr 1
        funext i
        cases i using Fin.cases <;> simp
      · change fee (a 0) + spend fee u (next (u (a 0))) ≤ _
        push_cast
        linarith [ha 0]
  let e := Fintype.equivFin I
  obtain ⟨D,hd⟩ := ordered _ (q ∘ e.symm) (fun v ↦ g (v ∘ e)) (fun j ↦ h _)
  exact ⟨D,fun x ↦ ⟨by simpa [Function.comp_def] using (hd (o x)).1,(hd (o x)).2⟩⟩

theorem add_spend (fee : Q → ℝ) (k : Y → Strategy Q A Z) (D : Strategy Q A Y) (o : Q → A) :
    spend fee o (follow k D) = spend fee o D + spend fee o (k (run o D)) := by
  induction D with
  | stop y => simp [follow,spend,queries,run]
  | ask q next ih =>
    simp only [follow,spend,queries,List.map_cons,List.sum_cons,run,add_assoc]
    exact congrArg (fee q + ·) (ih (o q))

theorem combine {g : X → Y} {h : X → I} (a : buys o fee g W) (b : buys o fee h B)
    (f : Y → I → Z) : buys o fee (fun x ↦ f (g x) (h x)) (W+B) := by
  obtain ⟨D,hD⟩ := a
  obtain ⟨F,hF⟩ := b
  let k := fun y ↦ follow (fun z ↦ Strategy.stop (f y z)) F
  refine ⟨follow k D,fun x ↦ ?_⟩
  rw [(run_follow k D _).1,add_spend,(hD x).1]
  unfold k
  rw [(run_follow _ F _).1,add_spend,(hF x).1]
  exact ⟨rfl,add_le_add (hD x).2 (by simpa [spend,queries] using (hF x).2)⟩

def attainable (rand : Bool) (o : X → Q → A) (fee : Q → ℝ) (V : X → Prop)
    (z : X → E) (ε δ W : ℝ) :=
  match rand with
  | false => ∃ D, ∀ x, V x → spend fee (o x) D ≤ W ∧ ‖z x - run (o x) D‖ ≤ ε
  | true => ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ ∧
      ∃ D, ∀ x, V x → works μ D (o x) fee (z x) ε δ W

omit [InnerProductSpace ℝ E] in
theorem mono {rand : Bool} {V : X → Prop} {z : X → E} (h : attainable rand o fee V z ε δ B)
    (hc : B ≤ W) : attainable rand o fee V z ε δ W := by
  cases rand with
  | false =>
    obtain ⟨D,hD⟩ := h
    exact ⟨D,fun x hx ↦ ⟨(hD x hx).1.trans hc,(hD x hx).2⟩⟩
  | true =>
    obtain ⟨Ω,m,μ,hμ,D,hD⟩ := h
    exact ⟨Ω,m,μ,hμ,D,fun x hx ↦ ⟨fun i ↦ ((hD x hx).1 i).trans hc,(hD x hx).2⟩⟩

omit [InnerProductSpace ℝ E] in
theorem finite {I : Type} [Fintype I] (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (V : X → Prop) (z : X → E) (g : I → X → E) (hg : ∀ i, buys o fee (g i) W)
    (ht : ∀ x, V x → ∑ i, p i * miss ε ‖z x - g i x‖ ≤ δ) :
    attainable true o fee V z ε δ W := by
  choose D hd using hg
  let m : MeasurableSpace I := ⊤
  have hm : MeasurableSingletonClass I := ⟨fun _ ↦ trivial⟩
  have h : ∑ i, ENNReal.ofReal (p i) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp i),hs,ENNReal.ofReal_one]
  let μ := PMF.ofFintype (fun i ↦ ENNReal.ofReal (p i)) h
  refine ⟨I,m,μ.toMeasure,inferInstance,D,fun x hx ↦
    ⟨fun i ↦ (hd i x).2,Integrable.of_finite,?_⟩⟩
  have hs' (i : I) : μ.toMeasure.real {i} = p i := by
    rw [Measure.real,μ.toMeasure_apply_singleton i (measurableSet_singleton _)]
    exact ENNReal.toReal_ofReal (hp i)
  rw [integral_fintype Integrable.of_finite]
  simpa only [hs',smul_eq_mul,fun i ↦ (hd i x).1] using ht x hx

omit [InnerProductSpace ℝ E] in
theorem exact_cost (rand : Bool) (V : X → Prop) (z : X → E) (hb : buys o fee z W)
    (he : 0 ≤ ε) (hd : 0 ≤ δ) : attainable rand o fee V z ε δ W := by
  cases rand with
  | false =>
    obtain ⟨D,hD⟩ := hb
    exact ⟨D,fun x _ ↦ ⟨(hD x).2,by simpa [(hD x).1] using he⟩⟩
  | true =>
    refine finite (fun _ : Unit ↦ 1) (by simp) (by simp) V z (fun _ ↦ z) (fun _ ↦ hb) ?_
    intro x _
    simpa [miss,not_lt.mpr he] using hd

def uniform (T : Type) [Fintype T] (_ : T) : ℝ := (Fintype.card T:ℝ)⁻¹

theorem uniform_total (T : Type) [Fintype T] [Nonempty T] : ∑ i, uniform T i = 1 := by
  simp [uniform,show (Fintype.card T:ℝ) ≠ 0 by positivity]

omit [Nonempty T] in
theorem uniform_mean (v : T → E) : center (uniform T) v = mean v := by
  simp only [center,uniform,← smul_sum,mean]

def draws (rand : Bool) (m : ℕ) := if rand then m else 0

theorem correct (rand : Bool) {m : ℕ} (hm : 0 < m) (V : X → Prop)
    (z g : X → E) (y : X → T → E) (hg : buys o fee g W)
    (ha : ∀ x, z x = g x + mean (y x)) (hy : ∀ x, V x → ∀ i, ‖y x i‖ ≤ B)
    (hd : ∀ t : Fin m → T, buys o fee (fun x ↦ g x + sample (y x) t) (W+m))
    (he : 0 < ε) (ht : B^2 ≤ ε^2 * (if rand then m*δ else 1)) :
    attainable rand o fee V z ε δ (W+draws rand m) := by
  cases rand with
  | false =>
    obtain ⟨D,hD⟩ := hg
    simp only [Bool.false_eq_true,ite_false,mul_one] at ht
    refine ⟨D,fun x hx ↦ ⟨by simpa [draws] using (hD x).2,?_⟩⟩
    rw [ha,(hD x).1,add_sub_cancel_left]
    exact (mean_le _ (hy x hx)).trans (by nlinarith)
  | true =>
    have h : B^2 ≤ m*ε^2*δ := by simpa [mul_left_comm,mul_comm,mul_assoc] using ht
    refine finite (law (uniform T)) (fun t ↦ prod_nonneg fun _ _ ↦ by
      unfold uniform; positivity) (total_law _ (uniform_total T) m) V z
      (fun t x ↦ g x + sample (y x) t) hd ?_
    intro x hx
    have hh := Random.tail (uniform T) (uniform_total T) hm he
      (fun _ ↦ by unfold uniform; positivity) _ (hy x hx) h
    rw [ha]
    simpa only [add_sub_add_left_eq_sub,uniform_mean] using hh

end CertifiedAttention.Price
