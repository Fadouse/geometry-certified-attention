module

public import CertifiedAttention.Moments

/-!
# Contact laws and the cubic width

Apply the bracket to equiprobable rows and control the cubic expansion by an explicit
fourth-order remainder. Here `v` is the variance and `D` bounds the absolute centered scores.
-/

@[expose] public section
noncomputable section
namespace CertifiedAttention.Bennett
open Finset Real Node
variable {ι : Type*} [Fintype ι] {v l u D : ℝ}

section Uniform
variable [Nonempty ι]

/-- Identify the uniform law's CGF with the score block's `kappa`. -/
theorem uniform_cgf (x : ι → ℝ) (h₁ : ∑ i, x i = 0)
    (h₂ : ∑ i, x i ^ 2 = Fintype.card ι * v) : (uniform x h₁ h₂).cgf = kappa x := by
  simp only [Law.cgf, Law.E, uniform, ← mul_sum, kappa, avg, boltz, div_eq_inv_mul]

/-- All scores and the CGF vanish in a centered block of zero variance. -/
theorem constant_block (x : ι → ℝ) (h : avg (fun i ↦ x i ^ 2) = 0) :
    (∀ i, x i = 0) ∧ kappa x = 0 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  have hs := (div_eq_zero_iff.mp h).resolve_right hn
  have hx (i : ι) : x i = 0 := sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (x j))).mp hs i (mem_univ _))
  refine ⟨hx, ?_⟩
  unfold kappa boltz; simp [hx, avg_const]

/-- Compute both clipped endpoints from the original envelope and
variance. -/
theorem capped_block (x : ι → ℝ) (hm : 2 ≤ Fintype.card ι) (hv : 0 < v)
    (h₁ : avg x = 0) (h₂ : avg (fun i ↦ x i ^ 2) = v)
    (hl : l < 0) (hu : 0 < u) (h : ∀ i, x i ∈ Set.Icc l u) :
    let t := √((Fintype.card ι - 1 : ℝ) * v)
    let a := max l (-t)
    let b := min u t
    (∀ i, x i ∈ Set.Icc a b) ∧ v ≤ -a * b ∧ B v a ≤ kappa x ∧ kappa x ≤ B v b ∧
      B v b - B v a ≤ v * (phi b - phi a) := by
  let t := √((Fintype.card ι - 1 : ℝ) * v)
  have hm' : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hm
  have ht : 0 < t := sqrt_pos.mpr (mul_pos (by linarith) hv)
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  have hz : ∑ i, x i = 0 := (div_eq_zero_iff.mp h₁).resolve_right hn
  have hq : ∑ i, x i ^ 2 = Fintype.card ι * v := ((div_eq_iff hn).mp h₂).trans (mul_comm _ _)
  have hc (i : ι) : x i ∈ Set.Icc (max l (-t)) (min u t) := by
    have hh : |x i| ≤ t := samuelson univ x hz (by simpa using hq) (mem_univ i)
    exact ⟨max_le (h i).1 (abs_le.mp hh).1, le_min (h i).2 (abs_le.mp hh).2⟩
  have ha := max_lt hl (neg_neg_of_pos ht)
  have hb := lt_min hu ht
  have hs := (uniform x hz hq).variance_cap hc
  obtain ⟨hmn, hmx⟩ := bracket (uniform x hz hq) hv ha hb hc
  rw [uniform_cgf] at hmn hmx
  exact ⟨hc, hs, hmn, hmx, (width hv ha hb hs).2⟩
end Uniform

variable (P : Law ι v)

/-- A uniform error on the support bounds the error in expectation. -/
theorem Law.compare {f g : ℝ → ℝ} {r : ℝ} (h : ∀ i, |f (P.x i) - g (P.x i)| ≤ r) :
    |P.E f - P.E g| ≤ r := by
  unfold Law.E
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, P.w i * r := sum_le_sum fun i _ ↦ by
      rw [← mul_sub, abs_mul, abs_of_nonneg (P.pos i)]
      exact mul_le_mul_of_nonneg_left (h i) (P.pos i)
    _ = _ := by rw [← sum_mul, P.total, one_mul]

/-- Control the linearization error of the logarithm above one. -/
theorem log_error {y : ℝ} (hy : 1 ≤ y) : |log y - (y - 1)| ≤ (y - 1) ^ 2 := by
  have hp := zero_lt_one.trans_le hy
  have h := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at h
  rw [abs_of_nonpos (sub_nonpos.mpr (log_le_sub_one_of_pos hp))]
  calc
    _ ≤ (y - 1) ^ 2 / y := by
      have he : (y - 1) ^ 2 / y = y - 2 + y⁻¹ := by field_simp; ring
      rw [he]; linarith
    _ ≤ _ := div_le_self (sq_nonneg _) hy

def cubicPoly (x : ℝ) := 1 + x + x ^ 2 / 2 + x ^ 3 / 6

/-- Bound the exponential's cubic Taylor remainder on the unit interval
about zero. -/
theorem exp_cubic {x : ℝ} (hx : |x| ≤ D) (hd : D ≤ 1) :
    |exp x - cubicPoly x| ≤ D ^ 4 := by
  have h := exp_bound (hx.trans hd) (n := 4) (by norm_num)
  norm_num [sum_range_succ, Nat.factorial] at h
  unfold cubicPoly
  convert h.trans (show _ ≤ D ^ 4 by
    linarith [pow_le_pow_left₀ (abs_nonneg x) hx 4, pow_nonneg ((abs_nonneg x).trans hx) 4]) using 2

/-- Expand the finite-law CGF with a uniform fourth-order remainder. -/
theorem Law.cubic (h : ∀ i, |P.x i| ≤ D) (hd : D ≤ 1) :
    |P.cgf - (v / 2 + P.E (fun x ↦ x ^ 3) / 6)| ≤ 2 * D ^ 4 := by
  have h2 := P.compare (f := exp) (g := fun x ↦ 1 + 1 * x + 0 * x ^ 2)
    (r := D ^ 2) (fun i ↦ by
      obtain ⟨hp, hq⟩ := Small.remainder (h i) hd
      rw [show 1 + 1 * P.x i + 0 * P.x i ^ 2 = 1 + P.x i by ring, ← sub_sub,
        abs_of_nonneg hp]
      linarith [sq_nonneg D])
  rw [P.E_quadratic, zero_mul, add_zero] at h2
  have hlog := log_error P.one_le_exp
  have hm := (P.compare (f := exp) (g := cubicPoly) (fun i ↦ exp_cubic (h i) hd))
  have he : P.E cubicPoly = 1 + v / 2 + P.E (fun x ↦ x ^ 3) / 6 := by
    simp only [Law.E, cubicPoly, mul_add, mul_one, ← mul_div_assoc, sum_add_distrib,
      ← sum_div, P.total, P.center, P.moment, add_zero]
  rw [he] at hm
  have hl : (P.E exp - 1) ^ 2 ≤ D ^ 4 := by
    simpa only [sq_abs, ← pow_mul] using pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [Law.cgf, abs_le]
  constructor <;> linarith [(abs_le.mp hm).1, (abs_le.mp hm).2,
    (abs_le.mp hlog).1, (abs_le.mp hlog).2]

/-- Compute the third moment of the extremal pair. -/
theorem atoms_third (hv : 0 < v) {a : ℝ} (ha : a ≠ 0) :
    (atoms hv ha).E (fun x ↦ x ^ 3) = v * (a - v / a) := by
  simp [Law.E, atoms]; field_simp; ring

/-- The two extremal CGFs differ by the paper's cubic coefficient with an
explicit uniform remainder, even as one contact approaches an endpoint. -/
theorem cubic_width (hv : 0 < v) (hl : l < 0) (hu : 0 < u) (hc : v ≤ -l * u)
    (hd : u - l ≤ 1) :
    |B v u - B v l - v * (u - l) / 6 * (1 - v / |l * u|)| ≤ 4 * (u - l) ^ 4 := by
  have hb {x : ℝ} (hx : x ∈ Set.Icc l u) : |x| ≤ u - l :=
    abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨hm, hp⟩ := atoms_supported hv hl hu hc
  have h₁ := (atoms hv hl.ne).cubic (fun i ↦ hb (hm i)) hd
  have h₂ := (atoms hv hu.ne').cubic (fun i ↦ hb (hp i)) hd
  rw [atoms_cgf, atoms_third] at h₁ h₂
  have he : v * (u - l) / 6 * (1 - v / |l * u|) =
      (v * (u - v / u) - v * (l - v / l)) / 6 := by
    rw [abs_of_neg (mul_neg_of_neg_of_pos hl hu)]
    field_simp [hl.ne, hu.ne']; ring
  rw [he, abs_le]
  constructor <;> linarith [(abs_le.mp h₁).1, (abs_le.mp h₁).2, (abs_le.mp h₂).1, (abs_le.mp h₂).2]

/-- The variance-based relative certificate has dimension-independent
quadratic term v/2, uniformly over all laws in the score ball. -/
theorem relative_error (hv : 0 ≤ v) (hu : 0 < u) (hc : v ≤ u^2) (hs : u ≤ 1) :
    |1 - exp (-(B v u)) - v/2| ≤ 5*u^3/4 := by
  rcases hv.eq_or_lt with h|h
  · subst v
    simp [B, div_self (pow_ne_zero 2 hu.ne')]
    positivity
  let Q := atoms h hu.ne'
  have hx (i : Bool) : |Q.x i| ≤ u := abs_le.mpr
    ((atoms_supported h (neg_neg_of_pos hu) hu (by linarith)).2 i)
  have h₂ := Q.compare (f:=exp) (g:=fun x ↦ 1 + 1*x + (1/2)*x^2)
      (r:=u^3/4) (fun i ↦ by
    have ht := exp_bound ((hx i).trans hs) (n:=3) (by norm_num)
    norm_num [sum_range_succ,Nat.factorial] at ht
    convert ht.trans (show _ ≤ u^3/4 by
      linarith [pow_le_pow_left₀ (abs_nonneg _) (hx i) 3, pow_nonneg hu.le 3]) using 2
    ring)
  rw [Q.E_quadratic,abs_le] at h₂
  have hlo := Q.one_le_exp
  have hhi : Q.E exp - 1 ≤ u^2 := by
    linarith [pow_le_pow_of_le_one hu.le hs (show 2 ≤ (3:ℕ) by decide),sq_nonneg u]
  have hsq : (Q.E exp - 1)^2 ≤ u^3 := by
    calc
      _ ≤ (u^2)^2 := pow_le_pow_left₀ (sub_nonneg.mpr hlo) hhi _
      _ ≤ u^3 := by rw [← pow_mul]; exact pow_le_pow_of_le_one hu.le hs (by decide)
  have hp := zero_lt_one.trans_le hlo
  have he : 1 - (Q.E exp)⁻¹ = Q.E exp - 1 - (Q.E exp - 1)^2 / Q.E exp := by
    field_simp
    ring
  rw [← atoms_cgf h hu.ne', exp_neg, Law.cgf, exp_log hp, he, abs_le]
  constructor <;> linarith [div_nonneg (sq_nonneg (Q.E exp - 1)) hp.le,
    div_le_self (sq_nonneg (Q.E exp - 1)) hlo, pow_nonneg hu.le 3]

section Probability
open MeasureTheory

/-- All attainable log masses, with no restriction on the number of atoms. -/
def logMasses (l u v : ℝ) : Set ℝ :=
  {z | ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
    (∀ᵐ x ∂μ, x ∈ Set.Icc l u) ∧ (∫ x, x ∂μ) = 0 ∧
    (∫ x, x^2 ∂μ) = v ∧ log (∫ x, exp x ∂μ) = z}

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem integrable_interval (hs : ∀ᵐ x ∂μ, x ∈ Set.Icc l u)
    {f : ℝ → ℝ} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=l) (b:=u)).exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C (hs.mono hC)

theorem quadratic_integral (hs : ∀ᵐ x ∂μ, x ∈ Set.Icc l u)
    (h₁ : (∫ x, x ∂μ) = 0) (h₂ : (∫ x, x^2 ∂μ) = v) (c b a : ℝ) :
    (∫ x, c + b*x + a*x^2 ∂μ) = c + a*v := by
  have hx := integrable_interval hs (continuous_id' (X:=ℝ))
  have hq : Integrable (fun x ↦ x^2) μ := integrable_interval hs (by fun_prop)
  have hb : Integrable (fun x ↦ c + b*x) μ := (integrable_const c).add (hx.const_mul b)
  rw [integral_add hb (hq.const_mul a),
    integral_add (integrable_const c) (hx.const_mul b), integral_const_mul, integral_const_mul,
    h₁, h₂, integral_const, probReal_univ, one_smul, mul_zero, add_zero]

/-- A real-valued law integrates the contact polynomial exactly as its
two-atom replacement does. -/
theorem contact_integral (hs : ∀ᵐ x ∂μ, x ∈ Set.Icc l u)
    (h₁ : (∫ x, x ∂μ) = 0) (h₂ : (∫ x, x^2 ∂μ) = v)
    (hv : 0 < v) {a : ℝ} (ha : a ≠ 0) :
    (∫ x, quad (-v/a) a x ∂μ) = (atoms hv ha).E exp := by
  let t := -v/a
  have eq : quad t a = fun x ↦ exp t * (1 - t + t^2 * phi (a - t)) +
      exp t * (1 - 2*t * phi (a - t)) * x + exp t * phi (a - t) * x^2 := by
    funext x; unfold quad; ring
  rw [← atoms_exact (atoms hv ha) hv ha, eq, quadratic_integral hs h₁ h₂,
    Law.E_quadratic]

theorem measure_bracket (hs : ∀ᵐ x ∂μ, x ∈ Set.Icc l u)
    (h₁ : (∫ x, x ∂μ) = 0) (h₂ : (∫ x, x^2 ∂μ) = v)
    (hv : 0 < v) (hl : l < 0) (hu : 0 < u) :
    v ≤ -l*u ∧ B v l ≤ log (∫ x, exp x ∂μ) ∧ log (∫ x, exp x ∂μ) ≤ B v u := by
  have hcap := quadratic_integral hs h₁ h₂ (-l*u) (l+u) (-1)
  have hp : 0 ≤ ∫ x, -l*u + (l+u)*x + -1*x^2 ∂μ := integral_nonneg_of_ae
    (hs.mono fun x hx ↦ by
      change (0:ℝ) ≤ -l*u + (l+u)*x + -1*x^2
      nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)])
  have he := integrable_interval hs continuous_exp
  have hi (b a : ℝ) : Integrable (quad b a) μ := integrable_interval hs (by unfold quad; fun_prop)
  have lower := integral_mono_ae (hi (-v/l) l) he
    (hs.mono fun x hx ↦ quad_le_exp _ hx.1)
  have upper := integral_mono_ae he (hi (-v/u) u)
    (hs.mono fun x hx ↦ exp_le_quad _ hx.2)
  rw [contact_integral hs h₁ h₂ hv hl.ne] at lower
  rw [contact_integral hs h₁ h₂ hv hu.ne'] at upper
  have hpos := zero_lt_one.trans_le (atoms hv hl.ne).one_le_exp
  rw [← atoms_cgf hv hl.ne, ← atoms_cgf hv hu.ne']
  exact ⟨by linarith, log_le_log hpos lower, log_le_log (hpos.trans_le lower) upper⟩

theorem two_atoms_mem (P : Law Bool v) (hs : ∀ i, P.x i ∈ Set.Icc l u) :
    P.cgf ∈ logMasses l u v := by
  let ν (b : Bool) := ENNReal.ofReal (P.w b) • Measure.dirac (P.x b)
  have total : P.w true + P.w false = 1 := by simpa using P.total
  have he (f : ℝ → ℝ) : (∫ x, f x ∂(ν true + ν false)) = P.E f := by
    have hi (b : Bool) : Integrable f (ν b) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure (hi true) (hi false)]
    simp [ν, integral_smul_measure, ENNReal.toReal_ofReal (P.pos _), Law.E]
  refine ⟨ν true + ν false, ⟨?_⟩, ae_add_measure_iff.mpr ⟨?_,?_⟩, ?_, ?_, ?_⟩
  · simp [ν, ← ENNReal.ofReal_add (P.pos _) (P.pos _), total]
  · apply Measure.ae_smul_measure
    simpa only [ae_dirac_eq, Filter.eventually_pure] using hs true
  · apply Measure.ae_smul_measure
    simpa only [ae_dirac_eq, Filter.eventually_pure] using hs false
  · exact (he (fun x ↦ x)).trans P.center
  · exact (he (fun x ↦ x^2)).trans P.moment
  · rw [he exp]; rfl

/-- The sharp endpoints are attained among all Borel probability laws. -/
theorem extrema (hv : 0 < v) (hl : l < 0) (hu : 0 < u) (hc : v ≤ -l*u) :
    IsLeast (logMasses l u v) (B v l) ∧ IsGreatest (logMasses l u v) (B v u) := by
  obtain ⟨hm,hp⟩ := atoms_supported hv hl hu hc
  have h (z : ℝ) (hz : z ∈ logMasses l u v) : B v l ≤ z ∧ z ≤ B v u := by
    obtain ⟨μ,hμ,hs,h₁,h₂,rfl⟩ := hz
    exact (measure_bracket hs h₁ h₂ hv hl hu).2
  exact ⟨⟨atoms_cgf hv hl.ne ▸ two_atoms_mem _ hm, fun z hz ↦ (h z hz).1⟩,
    ⟨atoms_cgf hv hu.ne' ▸ two_atoms_mem _ hp, fun z hz ↦ (h z hz).2⟩⟩

theorem mass_zero (hz : 0 ∈ Set.Icc l u) : logMasses l u 0 = {0} := by
  ext z
  constructor
  · rintro ⟨μ,hμ,hs,_,hv,rfl⟩
    have h := (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg x)
      (integrable_interval hs (continuous_id'.pow 2))).mp hv
    have he : exp =ᵐ[μ] fun _ ↦ (1:ℝ) := h.mono fun x hx ↦ by
      change exp x = 1
      rw [sq_eq_zero_iff.mp hx,exp_zero]
    simp [integral_congr_ae he]
  · rintro rfl
    exact ⟨Measure.dirac 0, by infer_instance, by simpa using hz,
      by simp, by simp, by simp⟩

end Probability

end CertifiedAttention.Bennett
