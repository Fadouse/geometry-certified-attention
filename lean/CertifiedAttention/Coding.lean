module

public import CertifiedAttention.MomentCode
public import CertifiedAttention.Boundaries

/-!
# Reading the answer from the hierarchy alone

The map from values to public sibling relations is chosen before the
query. The decoder takes these relations, the public keys and the query.
All error bounds hold simultaneously on an l1 ball of queries.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Code
open Finset Real Readout Block Node

variable {D T : Type} [Fintype D] [DecidableEq D] [Fintype T] [Nonempty T]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b m h n : ℕ} {M η a B ε : ℝ}

def oneNorm (q : D → ℝ) := ∑ i, |q i|

omit [DecidableEq D] in
theorem coefficients (q : D → ℝ) (j : ℕ) :
    ∑ f : Fin j → Option D, |∏ i, augment q 0 (f i)| = oneNorm q ^ j := by
  rw [show oneNorm q ^ j = ∏ _ : Fin j, ∑ i : Option D, |augment q 0 i| by
    simp [Fintype.sum_option,augment,oneNorm]]
  rw [Fintype.prod_sum (fun _ : Fin j ↦ fun i : Option D ↦ |augment q 0 i|)]
  simp only [Finset.abs_prod]

theorem stable (S T : (D → ℕ) → E) (q : D → ℝ) (hη : 0 ≤ η)
    (ht : ∀ ν, ∑ i, ν i ≤ h → ‖S ν - T ν‖ ≤ η) :
    ‖evaluate S h q 0 - evaluate T h q 0‖ ≤ exp (oneNorm q) * η := by
  have step (j : ℕ) (hj : j ≤ h) : ‖power S j q 0 - power T j q 0‖ ≤ oneNorm q ^ j * η := by
    rw [power,power,← sum_sub_distrib,← coefficients,sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun f _ ↦ ?_)
    rw [← smul_sub,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (ht _ ((degree f).trans hj)) (abs_nonneg _)
  have hp : 0 ≤ oneNorm q := sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [evaluate,evaluate,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (Real.sum_le_exp_of_nonneg hp (h+1)) hη))
  rw [sum_mul]
  refine sum_le_sum fun j hj ↦ ?_
  rw [← smul_sub,norm_smul_of_nonneg (by positivity),div_eq_inv_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (step _ (Nat.le_of_lt_succ (mem_range.mp hj))) (by positivity)

omit [DecidableEq D] in
theorem score_cap (k : D → ℝ) (q : D → ℝ) (hk : ∀ i, |k i| ≤ 1) :
    |affine q 0 k| ≤ oneNorm q := by
  rw [affine,zero_add]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hk i)

theorem full (s : T → ℝ) (v : T → E) :
    Tree.softmax s v = (avg (fun i ↦ exp (s i)))⁻¹ • weighted (fun i ↦ exp (s i)) v := by
  have hc : (Fintype.card T : ℝ) ≠ 0 := by positivity
  rw [Tree.softmax,avg,weighted,mean,smul_smul,inv_div]
  congr 1
  have hz : 0 < ∑ i, exp (s i) := sum_pos (fun _ _ ↦ exp_pos _) univ_nonempty
  field_simp

def answer (k : T → D → ℝ) (q : D → ℝ) (S : Table D m h b) (M a : ℝ) :=
  (avg (fun i ↦ exp (affine q 0 (k i))))⁻¹ • evaluate (readTable S M a) h q 0

theorem accurate (k : T → D → ℝ) (v : T → Vec m) (q : D → ℝ)
    (hk : ∀ i l, |k i l| ≤ 1) (hq : oneNorm q ≤ B) (hv : ∀ i, ‖v i‖ ≤ M)
    (ha : 0 < a) (hb : 1+2*M/a ≤ (2:ℝ)^b) (h : ℕ) :
    ‖Tree.softmax (fun i ↦ affine q 0 (k i)) v - answer k q (encode k v h b M a) M a‖ ≤
      exp (2*B) * (√(m:ℝ)*a + M * B^(h+1)/(h+1).factorial) := by
  let s := fun i ↦ affine q 0 (k i)
  have hs (i) : |s i| ≤ B := (score_cap _ _ (hk i)).trans hq
  have hc : exp (-B) ≤ avg (fun i ↦ exp (s i)) :=
    (avg_const (J:=T) _).symm.le.trans (avg_mono fun i ↦ exp_le_exp.mpr (abs_le.mp (hs i)).1)
  let S (ν : D → ℕ) := weighted (fun i ↦ mon ν (k i)) v
  have ht := stable S (readTable (encode k v h b M a) M a) q
    (by positivity : 0 ≤ √(m:ℝ)*a)
    (entry k v hk hv ha hb)
  have hp : evaluate S h q 0 = weighted (fun i ↦ Taylor.poly h (s i)) v :=
    read_poly (k:=k) (v:=v) (r:=h) (fun _ _ ↦ rfl) le_rfl q 0
  have h₁ : ‖weighted (fun i ↦ exp (s i)) v - evaluate S h q 0‖ ≤ Taylor.rem h B * M := by
    rw [hp,weighted,weighted,← mean_sub]
    apply mean_le
    intro i
    rw [← sub_smul,norm_smul,Real.norm_eq_abs]
    have he := Taylor.error h (hs i)
    exact mul_le_mul he (hv i) (norm_nonneg _) ((abs_nonneg _).trans he)
  have h₂ := ht.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hq) (by positivity))
  have hh : (avg (fun i ↦ exp (s i)))⁻¹ ≤ exp B := by
    simpa only [one_div,exp_neg,inv_inv] using one_div_le_one_div_of_le (exp_pos _) hc
  rw [answer,full,← smul_sub,norm_smul_of_nonneg (by
    exact inv_nonneg.mpr ((exp_pos _).le.trans hc))]
  refine (mul_le_mul hh ((norm_sub_le_norm_sub_add_norm_sub _ (evaluate S h q 0) _).trans
    (add_le_add h₁ h₂)) (norm_nonneg _) (exp_pos _).le).trans_eq ?_
  rw [two_mul,exp_add,Taylor.rem]
  ring

/-- One encoder for all queries. The only data-dependent input to the
decoder is the sibling relation, with no calls to the moment oracle. -/
theorem zero_reads (k : T → D → ℝ) (hk : ∀ i l, |k i l| ≤ 1)
    (ha : 0 < a) (hb : 1+2*M/a ≤ (2:ℝ)^b) (hn : m*(h+1)^Fintype.card D*b ≤ n)
    (he : exp (2*B) * (√(m:ℝ)*a + M * B^(h+1)/(h+1).factorial) ≤ ε) :
    ∃ (order : (T → Vec m) → Fin n → Bool)
      (decode : (Fin n → Bool × Bool → Bool × Bool → Bool) → (D → ℝ) → Vec m),
      ∀ v, (∀ i, ‖v i‖ ≤ M) → ∀ q, oneNorm q ≤ B →
      ‖Tree.softmax (fun i ↦ affine q 0 (k i)) v - decode (relation (order v)) q‖ ≤ ε := by
  obtain ⟨f⟩ := store (D:=D) hn
  let g := relation ∘ f
  have hg : Function.Injective g := distinguish.comp f.injective
  have : Nonempty (Table D m h b) := ⟨fun _ _ ↦ ⟨0, by positivity⟩⟩
  refine ⟨fun v ↦ f (encode k v h b M a),fun t q ↦ answer k q (Function.invFun g t) M a,
    fun v hv q hq ↦ ?_⟩
  change ‖_ - answer k q (Function.invFun g (g (encode k v h b M a))) M a‖ ≤ ε
  rw [Function.leftInverse_invFun hg _]
  exact (accurate k v q hk hq hv ha hb h).trans he

/-- Explicit logarithmic precision and degree. Choosing T of order
log(1/ε) gives a table of order T^(d+1) bits for fixed dimensions. -/
theorem precision {t : ℝ} (ht : 1 ≤ log t) (ht' : 1 < t)
    (hB : 0 ≤ B) (hB' : (2*B)^2 ≤ t) (hm : 0 < m) (hM : 0 ≤ M)
    (hsize : 1 + 2*M*√(m:ℝ) ≤ exp t) (hscale : M ≤ exp (t/2))
    (he : 2 * exp (2*B-t) ≤ ε) :
    let a := exp (-t) / √(m:ℝ)
    let h := ⌈4*t⌉₊
    let b := ⌈2*t/log 2⌉₊
    0 < a ∧ 1 + 2*M/a ≤ (2:ℝ)^b ∧
    exp (2*B) * (√(m:ℝ)*a + M*B^(h+1)/(h+1).factorial) ≤ ε := by
  have hpos : 0 < t := by linarith
  have hm' : 0 < √(m:ℝ) := by positivity
  have ht₀ : 1 ≤ exp t := Real.one_le_exp_iff.mpr hpos.le
  refine ⟨by positivity,?_,?_⟩
  · let b := ⌈2*t/log 2⌉₊
    have hlog : 0 < log 2 := Real.log_pos (by norm_num)
    have hb : 2*t ≤ b * log 2 := (div_le_iff₀ hlog).mp (Nat.le_ceil _)
    calc
      _ = 1+2*M*√(m:ℝ)*exp t := by rw [exp_neg]; field_simp
      _ ≤ exp t * exp t := by nlinarith [mul_le_mul_of_nonneg_right hsize (exp_pos t).le]
      _ = exp (2*t) := by rw [two_mul,exp_add]
      _ ≤ exp (b * log 2) := exp_le_exp.mpr hb
      _ = _ := by rw [exp_natCast_mul,exp_log (by norm_num : (0:ℝ)<2)]
  · let h := ⌈4*t⌉₊
    have horder : Boundaries.order t ≤ h :=
      Nat.ceil_mono (div_le_self (by positivity) ht)
    have htay := Boundaries.rem_bound hB ht' hB' h horder
    rw [Taylor.rem,mul_div_assoc] at htay
    have hb := le_of_mul_le_mul_left htay (exp_pos B)
    have hh : M * B^(h+1)/(h+1).factorial ≤ exp (-t) := by
      rw [mul_div_assoc,show -t = t/2 + -(3*t/2) by ring,exp_add]
      exact mul_le_mul hscale hb (by positivity) (exp_pos _).le
    have hy : √(m:ℝ) * (exp (-t)/√(m:ℝ)) = exp (-t) := by field_simp
    rw [hy]
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hh) (exp_pos _).le) ?_
    rw [← two_mul,mul_left_comm,← exp_add,← sub_eq_add_neg]
    exact he

end CertifiedAttention.Code
