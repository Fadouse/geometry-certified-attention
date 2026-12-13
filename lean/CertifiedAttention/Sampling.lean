module

public import CertifiedAttention.RandomGrid

/-!
# Sampling bounded vectors under a finite proposal law

The mean-square identity is proved for a finite product of draws with
replacement and vector values in an arbitrary real inner product space.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Random
open Finset Real Adaptive MeasureTheory
open scoped RealInnerProductSpace

variable {I : Type} [Fintype I] {E Q A X : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ε δ B : ℝ} {n : ℕ}

omit [InnerProductSpace ℝ E] in
theorem finite_law (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (V : X → Prop) (o : X → Q → A) (t : X → E) (D : I → Strategy Q A E)
    (hc : ∀ x, V x → ∀ i, cost (o x) (D i) ≤ n)
    (hp : ∀ x, V x → ∑ i, w i * miss ε ‖t x - run (o x) (D i)‖ ≤ δ) :
    possible V o t ε δ n := by
  let m : MeasurableSpace I := ⊤
  have hm : MeasurableSingletonClass I := ⟨fun _ ↦ trivial⟩
  have h : ∑ i, ENNReal.ofReal (w i) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw i),hs,ENNReal.ofReal_one]
  let p := PMF.ofFintype (fun i ↦ ENNReal.ofReal (w i)) h
  refine ⟨I,m,p.toMeasure,inferInstance,D,fun x hx ↦ ⟨hc x hx,Integrable.of_finite,?_⟩⟩
  have hs' (i : I) : p.toMeasure.real {i} = w i := by
    rw [Measure.real,p.toMeasure_apply_singleton i (measurableSet_singleton _)]
    exact ENNReal.toReal_ofReal (hw i)
  rw [integral_fintype Integrable.of_finite]
  simpa only [hs',smul_eq_mul] using hp x hx

def law (p : I → ℝ) (z : Fin n → I) := ∏ j, p (z j)

def center (p : I → ℝ) (v : I → E) := ∑ i, p i • v i

def sample (v : I → E) (z : Fin n → I) := (n:ℝ)⁻¹ • ∑ j, v (z j)

variable (p : I → ℝ) (hp : ∑ i, p i = 1)

include hp in
theorem total_law (n : ℕ) : ∑ z : Fin n → I, law p z = 1 := by
  rw [show (∑ z : Fin n → I, law p z) = ∏ _ : Fin n, ∑ i, p i from
    (Fintype.prod_sum (κ:=fun _ : Fin n ↦ I) (fun _ i ↦ p i)).symm]
  simp [hp]

include hp in
theorem shifted (v : I → E) (x : E) :
    ∑ i, p i * ‖v i + x‖^2 = (∑ i, p i * ‖v i‖^2) + 2 * ⟪center p v,x⟫ + ‖x‖^2 := by
  simp only [norm_add_sq_real,center,sum_inner,real_inner_smul_left,mul_add,
    sum_add_distrib,← sum_mul,hp,one_mul,mul_left_comm (p _) 2,← mul_sum]

include hp in
theorem second (v : I → E) (hv : center p v = 0) (n : ℕ) :
    (∑ z : Fin n → I, law p z * ‖∑ j, v (z j)‖^2) = n * ∑ i, p i * ‖v i‖^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) ↦ I)).sum_comp,Fintype.sum_prod_type,sum_comm]
    have h (z : Fin n → I) :
        (∑ i, law p (Fin.consEquiv (fun _ : Fin (n+1) ↦ I) (i,z)) *
          ‖∑ j, v (Fin.consEquiv (fun _ : Fin (n+1) ↦ I) (i,z) j)‖^2) =
          law p z * ((∑ i, p i * ‖v i‖^2) + ‖∑ j, v (z j)‖^2) := by
      simp only [law,Fin.prod_univ_succ,Fin.sum_univ_succ,Fin.consEquiv,Equiv.coe_fn_mk,
        Fin.cons_zero,Fin.cons_succ,mul_comm (p _) (∏ j, p (z j)),mul_assoc,← mul_sum]
      rw [shifted p hp,hv,inner_zero_left,mul_zero,add_zero]
    simp only [h,mul_add,sum_add_distrib,← sum_mul,total_law p hp,one_mul,ih]
    push_cast
    ring

include hp in
theorem variance (v : I → E) :
    center p (fun i ↦ v i - center p v) = 0 ∧
    (∑ i, p i * ‖v i - center p v‖^2) ≤ ∑ i, p i * ‖v i‖^2 := by
  constructor
  · simp only [center,smul_sub,sum_sub_distrib,← sum_smul,hp,one_smul,sub_self]
  · have h := shifted p hp v (-center p v)
    simp only [inner_neg_right,real_inner_self_eq_norm_sq,norm_neg,← sub_eq_add_neg] at h
    linarith [sq_nonneg ‖center p v‖]

include hp in
theorem mse (hn : 0 < n) (hw : ∀ i, 0 ≤ p i)
    (v : I → E) (hv : ∀ i, ‖v i‖ ≤ B) :
    (n:ℝ) * ∑ z : Fin n → I, law p z * ‖center p v - sample v z‖^2 ≤ B^2 := by
  let y := fun i ↦ v i - center p v
  have hn' : 0 < (n:ℝ) := by positivity
  have hstep (z : Fin n → I) :
      ‖∑ j, y (z j)‖^2 = (n:ℝ)^2 * ‖center p v - sample v z‖^2 := by
    have heq : ∑ j, y (z j) = (n:ℝ) • (sample v z - center p v) := by
      simp only [y,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ,sample,smul_sub,smul_inv_smul₀ hn'.ne']
    rw [heq,norm_smul,Real.norm_eq_abs,abs_of_pos hn',norm_sub_rev,mul_pow]
  have he := second p hp y (variance p hp v).1 n
  simp only [hstep,mul_left_comm (law p _) ((n:ℝ)^2),← mul_sum] at he
  have hv' : (∑ i, p i * ‖y i‖^2) ≤ B^2 := by
    refine (variance p hp v).2.trans ?_
    simpa only [← sum_mul,hp,one_mul] using sum_le_sum (s:=univ) (fun i _ ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hv i) 2) (hw i))
  apply le_of_mul_le_mul_left _ hn'
  rw [← mul_assoc,← sq,he]
  exact mul_le_mul_of_nonneg_left hv' hn'.le

omit hp in
theorem tail_of_mse (hn : 0 < n) (he : 0 < ε) (hw : ∀ i, 0 ≤ p i)
    (err : (Fin n → I) → ℝ)
    (h : (n:ℝ) * ∑ z, law p z * (err z)^2 ≤ n * ε^2 * δ) :
    ∑ z, law p z * miss ε (err z) ≤ δ := by
  have hbound (z : Fin n → I) : ε^2 * miss ε (err z) ≤ (err z)^2 := by
    unfold miss
    split
    next h => rw [mul_one]; exact pow_le_pow_left₀ he.le h.le 2
    next => rw [mul_zero]; positivity
  have hi := sum_le_sum (s:=univ) fun z _ ↦ mul_le_mul_of_nonneg_left (hbound z)
    (show 0 ≤ law p z from prod_nonneg fun _ _ ↦ hw _)
  simp only [mul_left_comm (law p _) (ε^2),← mul_sum] at hi
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)*ε^2 by positivity)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)).trans h

include hp in
theorem tail (hn : 0 < n) (he : 0 < ε) (hw : ∀ i, 0 ≤ p i)
    (v : I → E) (hv : ∀ i, ‖v i‖ ≤ B) (hb : B^2 ≤ n * ε^2 * δ) :
    ∑ z : Fin n → I, law p z * miss ε ‖center p v - sample v z‖ ≤ δ :=
  tail_of_mse p hn he hw _ ((mse p hp hn hw v hv).trans hb)

end CertifiedAttention.Random
