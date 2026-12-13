module

public import CertifiedAttention.Control

/-!
# Sampling from summaries and reading only the selected rows

The same batched program works for every key and value array on the
given partition. Its proposal can be computed from the first batch.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Random
open Finset Real Adaptive Oracle Readout RegularGrid Program Block Node
open CertifiedAttention.Tree

variable {Q E : Type*} {T D : Type} [Fintype T] [DecidableEq T] [Fintype D] [DecidableEq D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (k : T → D → ℝ) (q : D → ℝ) (r : ℕ) (node : Q → Finset T) (P : Layer T)
    {n m : ℕ} {ε δ M R θ : ℝ}

def scores (k : T → D → ℝ) (q : D → ℝ) (i : T) := affine q 0 (k i)

structure Head (E : Type*) where
  A : ℝ
  shift : ℝ
  z : ℝ
  avg : E
  corr : E

def access (q : D → ℝ) {r : ℕ} (S : Decoder.Summary D E r) : Head E :=
  let K := Decoder.extend S.keys
  let V := Decoder.extend S.mixed
  let a := power K 1 q 0
  ⟨S.size * exp a, a, evaluate K (r+1) q (-a), V 0,
    evaluate V r q (-a) - evaluate K r q (-a) • V 0⟩

def given {J : Type} [Fintype J] (s : J → ℝ) (v : J → E) (r : ℕ) : Head E :=
  ⟨offset s,avg s,Taylor.approx (r+1) s,mean v,response (Taylor.poly r) s v⟩

theorem access_eq {J : Type} [Fintype J] (k : J → D → ℝ) (v : J → E) :
    access q (Decoder.store k v r) = given (scores k q) v r := by
  have h := read_cell (Decoder.array_valid k v r)
    (Decoder.array_valid k (fun _ ↦ (1:ℝ)) (r+1)) q
  dsimp only at h
  obtain ⟨ha,hv,ht,hc⟩ := h
  rw [ha] at ht hc
  rw [hv] at hc
  simp only [access,Decoder.store,given,offset,hc,ht,hv,ha]
  rfl

def propose (a : P.I → Head E) (j : Sigma P.J) :=
  exp (a j.1).shift / ∑ i, (a i).A

def finish (t : Fin m → Sigma P.J) (a : P.I → Head E) (x : Fin m → ℝ) (v : Fin m → E) :=
  let A := ∑ i, (a i).A
  let X := fun j ↦ x j - (a (t j).1).shift
  let b := A⁻¹ * ∑ i, (a i).A * (a i).z
  let u := A⁻¹ • ∑ i, (a i).A • ((a i).z • (a i).avg + (a i).corr)
  ratio (u + (m:ℝ)⁻¹ • ∑ j, tailValue r (X j) (v j) (a (t j).1).avg)
    (b + (m:ℝ)⁻¹ • ∑ j, gap (r+1) (X j))

omit [Fintype T] in
theorem fields (id : P.I → Q) (hid : ∀ i, node (id i) = members P i) (v : T → E) (i : P.I) :
    access q (normalize (oracle k r node v (id i))) =
      given (group P (scores k q) i) (group P v i) r := by
  rw [normalize_oracle P k v r node id hid,access_eq]
  rfl

omit [Fintype T] in
theorem proposal_eq (id : P.I → Q) (hid : ∀ i, node (id i) = members P i) (v : T → E) :
    propose P (fun i ↦ access q (normalize (oracle k r node v (id i)))) =
      proposal (group P (scores k q)) := by
  simp only [fields k q r node P id hid]
  rfl

omit [Fintype T] in
theorem batch_sample (hr : ∀ i, ∃ j, node j = {i})
    (hc : ∀ i, ∃ j, node j = members P i) (t : Fin m → Sigma P.J) :
    ∃ alg : Strategy Q (Answer D E r) E, ∀ (k : T → D → ℝ) (v : T → E),
      let o := oracle k r node v
      run o alg = prediction (group P (scores k q)) (group P v) r t ∧
        cost o alg = Fintype.card P.I + m := by
  choose row hrow using hr
  choose id hid using hc
  let request : P.I ⊕ Fin m → Q := Sum.elim id (fun j ↦ row (P.enum (t j)))
  let endStep := fun (y : P.I ⊕ Fin m → Answer D E r) ↦
    finish r P t (fun i ↦ access q (normalize (y (.inl i))))
      (fun j ↦ affine q 0 (singletonKey (y (.inr j)))) (fun j ↦ singletonValue (y (.inr j)))
  obtain ⟨alg,ha⟩ := batch request endStep
  refine ⟨alg,fun k v ↦ ?_⟩
  let reply := oracle k r node v ∘ request
  have h₁ (i : P.I) : access q (normalize (reply (.inl i))) =
      given (group P (scores k q) i) (group P v i) r := fields k q r node P id hid v i
  have h₂ (j : Fin m) : singletonValue (reply (.inr j)) = group P v (t j).1 (t j).2 := by
    change singletonValue (oracle k r node v (row (P.enum (t j)))) = _
    simp [singletonValue,oracle,hrow,vectorRead,zeroIndex,mon,group]
  have h₃ (j : Fin m) : singletonKey (reply (.inr j)) = k (P.enum (t j)) := by
    change singletonKey (oracle k r node v (row (P.enum (t j)))) = _
    funext i
    simp only [singletonKey,oracle,hrow,keySum,sum_singleton,coordinate]
  dsimp only
  rw [(ha _).1,(ha _).2,Fintype.card_sum,Fintype.card_fin]
  refine ⟨?_,rfl⟩
  change endStep reply = _
  simp only [endStep,h₁,h₂,h₃]
  rfl

theorem level (hr : ∀ i, ∃ j, node j = {i})
    (hc : ∀ i, ∃ j, node j = members P i) (hm : 0 < m)
    (hn : Fintype.card P.I + m ≤ n) (V : (T → E) → Prop)
    (he : 0 < ε) (hb : noise r M R θ ≤ m * ε^2 * δ)
    (hs : ∀ i j, |dev (group P (scores k q) i) j| ≤ θ)
    (hv : ∀ v, V v → (∀ i j, ‖group P v i j‖ ≤ M) ∧
      ∀ i j, ‖group P v i j - mean (group P v i)‖ ≤ R) :
    possible V (oracle k r node) (softmax (scores k q)) ε δ n := by
  choose alg ha using batch_sample (E:=E) (m:=m) q r node P hr hc
  let s := group P (scores k q)
  refine finite_law (law (proposal s)) (fun _ ↦ prod_nonneg fun _ _ ↦ nonnegative _ _)
    (total_law _ (normalized s) m) V _ _ alg (fun v _ t ↦ (ha t k v).2.le.trans hn)
    (fun v h ↦ ?_)
  have hh := guarantee s (group P v) r hm he (hv v h).1 (hv v h).2 hs hb
  rw [regroup P]
  exact le_trans (le_of_eq (sum_congr rfl fun t _ ↦ by rw [(ha t k v).1])) hh

omit [DecidableEq T] in
theorem exact_scan (hr : ∀ i, ∃ j, node j = {i}) (hn : Fintype.card T ≤ n)
    (V : (T → E) → Prop) (he : 0 ≤ ε) (hd : 0 ≤ δ) :
    possible V (oracle k r node) (softmax (scores k q)) ε δ n := by
  obtain ⟨alg,ha⟩ := scan (E:=E) r q node hr
  let runScan := simulate (fun _ ↦ id) Result.output alg
  have h (v : T → E) : run (oracle k r node v) runScan = softmax (scores k q) v ∧
      cost (oracle k r node v) runScan ≤ n := by
    obtain ⟨hr,hc⟩ := simulation (fun _ ↦ id) Result.output alg (oracle k r node v)
    rw [show (fun i ↦ id (oracle k r node v i)) = oracle k r node v from rfl,
      (ha k v).1] at hr
    exact ⟨hr,hc.le.trans ((ha k v).2.le.trans hn)⟩
  refine finite_law (fun _ : Unit ↦ 1) (by simp) (by simp) V _ _
    (fun _ ↦ runScan) (fun v _ _ ↦ (h v).2) ?_
  intro v _
  simpa [miss,(h v).1,not_lt.mpr he] using hd

end CertifiedAttention.Random
