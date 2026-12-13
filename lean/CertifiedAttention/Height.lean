module

public import CertifiedAttention.Smooth

/-!
# Uniform lower bounds for the tilted hidden signal

Bounding cosh directly on the full score range avoids a separate warm-up
depth. Constants depend on the order, dimension and fixed problem parameters.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Strips
open Finset Real Hidden Window Resolution CertifiedAttention.Lattice

variable {s t d m : ℕ} {β R M L : ℝ}

def coefficient (s : ℕ) (β : ℝ) := ∏ i : Fin s, β * place i / cosh β
def attenuation (d : ℕ) (β : ℝ) := (exp (-β) / exp β) * (2/π)^(d+1)
def smoothConst (d s : ℕ) (M L R β : ℝ) :=
  smoothAmp d s 1 M L R * attenuation d β * coefficient s β

theorem coefficient_pos (s : ℕ) (hb : 0 < β) : 0 < coefficient s β :=
  prod_pos fun i _ ↦ div_pos (mul_pos hb (by unfold place; positivity))
    (zero_lt_one.trans_le (one_le_cosh _))

theorem attenuation_pos (d : ℕ) (β : ℝ) : 0 < attenuation d β := by
  unfold attenuation; positivity

theorem smoothConst_pos (d s : ℕ) (hm : 0 < M) (hl : 0 < L) (hr : 0 < R) (hb : 0 < β) :
    0 < smoothConst d s M L R β :=
  mul_pos (mul_pos (lt_min hm (by positivity)) (attenuation_pos d β)) (coefficient_pos s hb)

theorem tanh_lower {x : ℝ} (hx : 0 ≤ x) (h : x ≤ β) :
    x / cosh β ≤ tanh x := by
  rw [tanh_eq_sinh_div_cosh]
  have hh := self_le_sinh_iff.mpr hx
  exact div_le_div₀ (hx.trans hh) hh (zero_lt_one.trans_le (one_le_cosh _))
    (cosh_le_cosh.mpr (by rw [abs_of_nonneg hx, abs_of_nonneg (hx.trans h)]; exact h))

theorem response_lower (hb : 0 < β) (s t : ℕ) :
    coefficient s β * scale t ^ s ≤ response s (β/↑((2:ℕ)^t)) := by
  have hs := scale_pos t
  have hh (i : Fin s) : 0 < place i := by unfold place; positivity
  have he (i : Fin s) : place i ≤ 1 := scale_le (i.val+1)
  have ht (i : Fin s) :
      β * place i / cosh β * scale t ≤ tanh (β/↑((2:ℕ)^t) * place i) := by
    have h : β/↑((2:ℕ)^t) = β * scale t := by simp [scale,div_eq_mul_inv]
    rw [h]
    have h₀ : 0 ≤ β * scale t * place i := mul_nonneg (by positivity) (hh i).le
    exact le_trans (le_of_eq (by ring)) (tanh_lower h₀
      ((mul_le_of_le_one_right (by positivity) (he i)).trans
        (mul_le_of_le_one_right hb.le (scale_le t))))
  have hc : ∀ i : Fin s, 0 ≤ β * place i / cosh β * scale t := fun i ↦
    mul_nonneg (div_nonneg (mul_nonneg hb.le (hh i).le) (zero_le_one.trans (one_le_cosh _))) hs.le
  simpa only [coefficient,response,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] using
    prod_le_prod₀ (s := univ) (fun i _ ↦ hc i) (fun i _ ↦ ht i)

theorem residual_bound (hb : 0 < β) (t : ℕ) (y : Rest d s m) :
    |residual (β / ↑((2:ℕ)^t)) y| ≤ β := by
  have h : β/↑((2:ℕ)^t) = β * scale t := by simp [scale,div_eq_mul_inv]
  have hs := scale_pos t
  rw [residual,h,abs_mul,abs_of_pos (mul_pos hb hs), abs_div,
    abs_of_pos (by positivity : (0:ℝ) < 2^s)]
  exact (mul_le_of_le_one_right (by positivity)
    ((div_le_one (by positivity)).mpr ((mid_le _).trans
      (one_le_pow₀ (by norm_num))))).trans (mul_le_of_le_one_right hb.le (scale_le t))

theorem tilted_lower {J : Type*} [Fintype J] [Nonempty J] (z w : J → ℝ)
    (hz : ∀ i, |z i| ≤ β) (hw : ∀ i, 0 ≤ w i)
    {a : ℝ} (ha : 0 ≤ a) (h : (Fintype.card J:ℝ)*a ≤ ∑ i, w i) :
    exp (-β) / exp β * a ≤ tilted z w := by
  have hpos : 0 < ∑ i, exp (z i) := sum_pos (fun _ _ ↦ exp_pos _) univ_nonempty
  have hd : (∑ i, exp (z i)) ≤ (Fintype.card J:ℝ)*exp β := by
    simpa only [sum_const,card_univ,nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun i _ ↦ exp_le_exp.mpr (abs_le.mp (hz i)).2)
  rw [tilted, le_div_iff₀ hpos]
  calc
    _ ≤ exp (-β)/exp β * a * ((Fintype.card J:ℝ)*exp β) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ = exp (-β) * ((Fintype.card J:ℝ)*a) := by field_simp
    _ ≤ exp (-β) * ∑ i, w i := mul_le_mul_of_nonneg_left h (exp_pos _).le
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
        (exp_le_exp.mpr (abs_le.mp (hz i)).1) (hw i)

theorem amp_lower (t : ℕ) (hm : 0 ≤ M) (hl : 0 ≤ L) (hr : 0 ≤ R) :
    smoothAmp d s 1 M L R * scale t ≤ smoothAmp d s (2^t) M L R := by
  have ht := scale_pos t
  refine le_min ((mul_le_of_le_one_right (smooth_nonneg hm hl hr) (scale_le t)).trans
    (min_le_left _ _)) ?_
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) ht.le).trans_eq ?_
  simp only [scale, Nat.cast_one, div_one, Nat.cast_pow, Nat.cast_ofNat]
  ring

theorem bounded_height (hb : 0 < β) (hm : 0 < M) (d s t m : ℕ) [NeZero m] :
    ∃ H, Oracle.Signal (enum d s (2^t) m) (family d s (2^t) m M (fun _ ↦ 1)) (score β) H ∧
      M * coefficient s β * scale t ^ s ≤ H := by
  refine ⟨_,height β M _,?_⟩
  have hz : 0 < ∑ y : Rest d s m, exp (residual (β / ↑((2:ℕ)^t)) y) :=
    sum_pos (fun _ _ ↦ exp_pos _) univ_nonempty
  simp only [tilted,mul_one,div_self hz.ne',mul_assoc M]
  exact mul_le_mul_of_nonneg_left (response_lower hb s t) hm.le

theorem smooth_height (hb : 0 < β) (hm : 0 < M) (hl : 0 < L) (hr : 0 < R) (d s t m : ℕ)
    [NeZero m] :
    ∃ H, Oracle.Signal (enum d s (2^t) m)
      (family d s (2^t) m (smoothAmp d s (2^t) M L R) mask) (score β) H ∧
      smoothConst d s M L R β * scale t ^ (s+1) ≤ H := by
  refine ⟨_,height β _ _,?_⟩
  have hw : attenuation d β ≤ tilted (residual (β / ↑((2:ℕ)^t))) (mask (d:=d) (s:=s) (m:=m)) :=
    tilted_lower _ _ (residual_bound hb t) mask_nonneg (by positivity) sum_mask
  have hh := mul_le_mul (amp_lower (d:=d) (s:=s) t hm.le hl.le hr.le) hw
    (attenuation_pos _ _).le (smooth_nonneg hm.le hl.le hr.le)
  have ht := scale_pos t
  have hc := coefficient_pos s hb
  have ha := smooth_nonneg (s:=s) (d:=d) (o:=1) hm.le hl.le hr.le
  have hw' := attenuation_pos d β
  refine le_trans (le_of_eq ?_) (mul_le_mul hh (response_lower hb s t) (by positivity)
    (mul_nonneg (smooth_nonneg hm.le hl.le hr.le) (hw'.le.trans hw)))
  rw [smoothConst, pow_succ]
  ring

end CertifiedAttention.Strips
