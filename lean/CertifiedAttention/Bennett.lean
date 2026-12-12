module

public import CertifiedAttention.Potential

/-!
# Theorem 4(i–iii) · Eqs. (8)–(9)

The parameter `v` denotes the variance, not the standard deviation. Write `l` and `u` for the
support endpoints. An integral remainder proves both contact inequalities without dividing by
a possibly zero displacement. The finite law `Law` need not be uniform.
-/

@[expose] public section
noncomputable section
namespace CertifiedAttention.Bennett
open Finset Real

def phi (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, (1 - t) * exp (t * x)

/-- Theorem 4(iii), Eq. (9). The integral remainder is nonnegative, including at the origin. -/
theorem phi_nonneg (x : ℝ) : 0 ≤ phi x := by
  apply intervalIntegral.integral_nonneg zero_le_one
  exact fun t ht ↦ mul_nonneg (sub_nonneg.mpr ht.2) (exp_pos _).le

/-- Theorem 4(iii), Eq. (9). Monotonicity follows pointwise inside the remainder integral. -/
theorem phi_mono : Monotone phi := by
  intro x y h
  apply intervalIntegral.integral_mono_on zero_le_one
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  intro t ht
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ht.1))
    (sub_nonneg.mpr ht.2)

/-- Theorem 4(ii–iii), Eq. (9). Evaluate the remainder by the fundamental theorem of calculus. -/
theorem exp_remainder (x : ℝ) : exp x = 1 + x + x ^ 2 * phi x := by
  have d : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u ↦ exp (u * x) * (1 + (1 - u) * x))
        (x ^ 2 * ((1 - t) * exp (t * x))) t := by
    intro t _
    convert (((hasDerivAt_id' t).mul_const x).exp.mul
      ((((hasDerivAt_id' t).const_sub 1).mul_const x).const_add 1)) using 1
    ring
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt d
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_const_mul] at eq
  simp only [one_mul, sub_self, zero_mul, add_zero, mul_one, exp_zero, sub_zero] at eq
  unfold phi
  linarith

/-- Theorem 4(ii). Touch the exponential at `t` and interpolate it also at `a`. -/
def quad (t a x : ℝ) : ℝ := exp t * (1 + (x - t) + (x - t) ^ 2 * phi (a - t))

/-- Theorem 4(ii), Eq. (8). The quadratic agrees with the exponential at the double contact. -/
theorem quad_self (t a : ℝ) : quad t a t = exp t := by simp [quad]

/-- Theorem 4(ii), Eq. (8). The quadratic interpolates the support endpoint. -/
theorem quad_endpoint (t a : ℝ) : quad t a a = exp a := by
  rw [quad, ← exp_remainder, ← exp_add]
  ring_nf

/-- Theorem 4(ii), Eq. (8). Right-endpoint interpolation majorizes the exponential on the left
half-line. -/
theorem exp_le_quad (t : ℝ) {x a : ℝ} (h : x ≤ a) : exp x ≤ quad t a x := by
  rw [← quad_endpoint t x, quad, quad]
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left (phi_mono (sub_le_sub_right h t)) (sq_nonneg _)) _)
    (exp_pos t).le

/-- Theorem 4(ii), Eq. (8). Left-endpoint interpolation minorizes the exponential on the right
half-line. -/
theorem quad_le_exp (t : ℝ) {x a : ℝ} (h : a ≤ x) : quad t a x ≤ exp x := by
  rw [← quad_endpoint t x, quad, quad]
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left (phi_mono (sub_le_sub_right h t)) (sq_nonneg _)) _)
    (exp_pos t).le

/-- Theorem 4(i). Samuelson's finite-population cap, also for a singleton. -/
theorem samuelson {ι : Type*} (C : Finset ι) (x : ι → ℝ) {v : ℝ}
    (h₁ : ∑ i ∈ C, x i = 0) (h₂ : ∑ i ∈ C, x i ^ 2 = C.card * v)
    {i : ι} (hi : i ∈ C) : |x i| ≤ √((C.card - 1 : ℝ) * v) := by
  classical
  have h := share_sq_le (C.erase i) x
  have hc : 1 ≤ C.card := card_pos.mpr ⟨i, hi⟩
  rw [sum_erase_eq_sub hi, sum_erase_eq_sub hi, card_erase_of_mem hi,
      Nat.cast_sub hc, Nat.cast_one, h₁, h₂] at h
  have hp : (0 : ℝ) < C.card := by exact_mod_cast Nat.lt_of_succ_le hc
  rw [← sqrt_sq_eq_abs]
  apply sqrt_le_sqrt
  apply le_of_mul_le_mul_left _ hp
  nlinarith

/-- Theorem 4. A finite, not necessarily uniform, centred law of second moment `v`. -/
structure Law (ι : Type*) [Fintype ι] (v : ℝ) where
  w : ι → ℝ
  x : ι → ℝ
  pos : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  center : ∑ i, w i * x i = 0
  moment : ∑ i, w i * x i ^ 2 = v

variable {ι : Type*} [Fintype ι] {v : ℝ} (P : Law ι v)

def Law.E (f : ℝ → ℝ) : ℝ := ∑ i, P.w i * f (P.x i)

def Law.cgf : ℝ := log (P.E exp)

/-- Theorem 4(ii). A finite law preserves pointwise ordering on its support. -/
theorem Law.E_mono {f g : ℝ → ℝ} (h : ∀ i, f (P.x i) ≤ g (P.x i)) : P.E f ≤ P.E g :=
  sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h i) (P.pos i)

/-- Theorem 4(ii). Only the constant and quadratic coefficients survive averaging at mean zero. -/
theorem Law.E_quadratic (c b a : ℝ) :
    P.E (fun x ↦ c + b * x + a * x ^ 2) = c + a * v := by
  calc
    _ = ∑ i, (c * P.w i + b * (P.w i * P.x i) + a * (P.w i * P.x i ^ 2)) := by
      apply sum_congr rfl; intro i _; ring
    _ = _ := by simp only [sum_add_distrib, ← mul_sum, P.total, P.center, P.moment]; ring

/-- Theorem 4(ii), Eq. (8). Evaluate the contact polynomial from its first two moments. -/
theorem Law.E_quad (t a : ℝ) :
    P.E (quad t a) = exp t * (1 - t + (t ^ 2 + v) * phi (a - t)) := by
  have eq : quad t a = fun x ↦ exp t * (1 - t + t ^ 2 * phi (a - t)) +
      (exp t * (1 - 2 * t * phi (a - t))) * x + (exp t * phi (a - t)) * x ^ 2 := by
    funext x; unfold quad; ring
  rw [eq, P.E_quadratic]; ring

/-- Theorem 4(iii), Eq. (4). The exponential lies above its tangent at the origin. -/
theorem Law.one_le_exp : 1 ≤ P.E exp := by
  have h := P.E_mono (f := fun x ↦ 1 + 1 * x + 0 * x ^ 2) (g := exp)
    (fun i ↦ by simpa [add_comm] using add_one_le_exp (P.x i))
  rw [P.E_quadratic] at h
  simpa using h

/-- Theorem 4(iii), Eq. (4). A centered law has nonnegative log moment generating function. -/
theorem Law.cgf_nonneg : 0 ≤ P.cgf := log_nonneg P.one_le_exp

/-- Theorem 4, zero-variance case. Zero second moment forces every positive-weight score to vanish. -/
theorem Law.zero_variance (hv : v = 0) : P.cgf = 0 := by
  have h := (sum_eq_zero_iff_of_nonneg
    (s := univ) (fun i _ ↦ mul_nonneg (P.pos i) (sq_nonneg (P.x i)))).mp (P.moment.trans hv)
  have hsum : P.E exp = 1 := by
    rw [Law.E, ← P.total]
    apply sum_congr rfl
    intro i hi
    rcases mul_eq_zero.mp (h i hi) with e | e
    · simp [e]
    · simp [sq_eq_zero_iff.mp e]
  rw [Law.cgf, hsum, log_one]

/-- Theorem 4(i). Averaging the support product gives the Bhatia–Davis cap. -/
theorem Law.variance_cap {l u : ℝ} (h : ∀ i, P.x i ∈ Set.Icc l u) : v ≤ -l * u := by
  have hb : 0 ≤ P.E (fun x ↦ -l * u + (u + l) * x + (-1) * x ^ 2) := by
    apply sum_nonneg
    intro i _
    apply mul_nonneg (P.pos i)
    nlinarith [mul_nonneg (sub_nonneg.mpr (h i).2) (sub_nonneg.mpr (h i).1)]
  rw [P.E_quadratic] at hb
  linarith

def B (v a : ℝ) : ℝ := log (a ^ 2 / (a ^ 2 + v) * exp (-v / a) +
    v / (a ^ 2 + v) * exp a)

def atoms (hv : 0 < v) {a : ℝ} (ha : a ≠ 0) : Law Bool v where
  w b := if b then v / (a ^ 2 + v) else a ^ 2 / (a ^ 2 + v)
  x b := if b then a else -v / a
  pos b := by cases b <;> simp <;> positivity
  total := by simp; field_simp; ring
  center := by simp; field_simp; ring
  moment := by simp; field_simp

/-- Theorem 4(ii), Eq. (8). The two-atom law has the claimed log moment generating function. -/
theorem atoms_cgf (hv : 0 < v) {a : ℝ} (ha : a ≠ 0) : (atoms hv ha).cgf = B v a := by
  simp [Law.cgf, Law.E, atoms, B, add_comm]

/-- Theorem 4(ii), Eq. (8). Its exponential average equals the contact quadratic average of any
matching law. -/
theorem atoms_exact (hv : 0 < v) {a : ℝ} (ha : a ≠ 0) :
    P.E (quad (-v / a) a) = (atoms hv ha).E exp := by
  rw [P.E_quad, ← (atoms hv ha).E_quad]
  apply sum_congr rfl
  intro b _
  cases b <;> simp [atoms, quad_self, quad_endpoint]

variable {l u : ℝ}

/-- Theorem 4(i–ii), Eq. (8). The variance cap puts both pairs of atoms inside the interval. -/
theorem atoms_supported (hv : 0 < v) (hl : l < 0) (hu : 0 < u) (hc : v ≤ -l * u) :
    (∀ b, (atoms hv hl.ne).x b ∈ Set.Icc l u) ∧ (∀ b, (atoms hv hu.ne').x b ∈ Set.Icc l u) := by
  have hm : l ≤ -v / u := (le_div_iff₀ hu).mpr (by linarith)
  have hp : -v / l ≤ u := (div_le_iff_of_neg hl).mpr (by linarith)
  have hn : -v / u ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hu.le
  have hz : 0 ≤ -v / l := div_nonneg_of_nonpos (by linarith) hl.le
  constructor <;> intro b <;> cases b <;> simp [atoms, hm, hp, hl.le.trans hz, hn.trans hu.le, (hl.trans hu).le]

/-- Theorem 4(ii), Eq. (8). The two extremal laws give the sharp two-sided CGF bracket. -/
theorem bracket (hv : 0 < v) (hl : l < 0) (hu : 0 < u) (h : ∀ i, P.x i ∈ Set.Icc l u) :
    B v l ≤ P.cgf ∧ P.cgf ≤ B v u := by
  rw [← atoms_cgf hv hl.ne, ← atoms_cgf hv hu.ne']
  constructor
  · apply log_le_log (zero_lt_one.trans_le (atoms hv hl.ne).one_le_exp)
    rw [← atoms_exact P hv hl.ne]
    exact P.E_mono fun i ↦ quad_le_exp _ (h i).1
  · apply log_le_log (zero_lt_one.trans_le P.one_le_exp)
    rw [← atoms_exact P hv hu.ne']
    exact P.E_mono fun i ↦ exp_le_quad _ (h i).2

/-- Theorem 4(iii), Eq. (9). Apply the origin-based quadratics to bound the exponential moment. -/
theorem Law.mgf_bounds (h : ∀ i, P.x i ∈ Set.Icc l u) :
    1 + v * phi l ≤ P.E exp ∧ P.E exp ≤ 1 + v * phi u := by
  have eq (a : ℝ) : 1 + v * phi a = P.E (quad 0 a) := by rw [P.E_quad]; simp
  rw [eq, eq]
  exact ⟨P.E_mono fun i ↦ quad_le_exp _ (h i).1, P.E_mono fun i ↦ exp_le_quad _ (h i).2⟩

/-- Theorem 4(iii), Eq. (9). Control the log gap by variance times the difference of remainder
coefficients. -/
theorem width (hv : 0 < v) (hl : l < 0) (hu : 0 < u) (hc : v ≤ -l * u) :
    0 ≤ B v u - B v l ∧ B v u - B v l ≤ v * (phi u - phi l) := by
  obtain ⟨hm, hp⟩ := atoms_supported hv hl hu hc
  have hlo := ((atoms hv hl.ne).mgf_bounds hm).1
  have hup := ((atoms hv hu.ne').mgf_bounds hp).2
  constructor
  · have h := (bracket (atoms hv hl.ne) hv hl hu hm).2
    rw [atoms_cgf] at h
    exact sub_nonneg.mpr h
  rw [← atoms_cgf hv hl.ne, ← atoms_cgf hv hu.ne', Law.cgf, Law.cgf]
  have h1 := (atoms hv hl.ne).one_le_exp
  have h2 := (atoms hv hu.ne').one_le_exp
  have h3 := zero_lt_one.trans_le h1
  have h4 := zero_lt_one.trans_le h2
  rw [← log_div h4.ne' h3.ne']
  refine (log_le_sub_one_of_pos (div_pos h4 h3)).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ h3]
  have h5 := mul_nonneg hv.le (sub_nonneg.mpr (phi_mono (hl.trans hu).le))
  nlinarith [mul_nonneg h5 (sub_nonneg.mpr h1)]

/-- Theorem 4(iii), Eq. (9). Keep the one-sided logarithmic bounds and the support cap. -/
theorem log_bounds (hv : 0 < v) (hl : l < 0) (hu : 0 < u) (hc : v ≤ -l * u) :
    log (1 + v * phi l) ≤ B v l ∧ B v u ≤ min u (log (1 + v * phi u)) := by
  obtain ⟨hm, hp⟩ := atoms_supported hv hl hu hc
  rw [← atoms_cgf hv hl.ne, ← atoms_cgf hv hu.ne']
  have ha := zero_lt_one.trans_le (atoms hv hu.ne').one_le_exp
  refine ⟨log_le_log (by have := phi_nonneg l; positivity) ((atoms hv hl.ne).mgf_bounds hm).1,
    le_min ?_ (log_le_log ha ((atoms hv hu.ne').mgf_bounds hp).2)⟩
  have hi := (atoms hv hu.ne').E_mono (f := exp) (g := fun _ ↦ exp u)
    (fun b ↦ exp_le_exp.mpr (hp b).2)
  have ht : (atoms hv hu.ne').E (fun _ ↦ exp u) = exp u := by
    rw [Law.E, ← sum_mul, (atoms hv hu.ne').total, one_mul]
  exact (log_le_log ha (hi.trans_eq ht)).trans_eq (log_exp u)

/-- Theorem 4(iii), Eq. (9). Specialize the gap to a symmetric envelope of half-width `θ`. -/
theorem sinh_width (hv : 0 < v) (hl : l < 0) (hu : 0 < u) (hc : v ≤ -l * u)
    {θ : ℝ} (hm : -θ ≤ l) (hp : u ≤ θ) : B v u - B v l ≤ 2 * (sinh θ - θ) := by
  have hvθ : v ≤ θ ^ 2 := hc.trans (by
    rw [sq]; exact mul_le_mul (by linarith : -l ≤ θ) hp hu.le (hu.le.trans hp))
  calc
    _ ≤ v * (phi u - phi l) := (width hv hl hu hc).2
    _ ≤ θ ^ 2 * (phi θ - phi (-θ)) := mul_le_mul hvθ
      (sub_le_sub (phi_mono hp) (phi_mono hm))
      (sub_nonneg.mpr (phi_mono (hl.trans hu).le)) (sq_nonneg _)
    _ = _ := by
      rw [sinh_eq, exp_remainder θ, exp_remainder (-θ)]; ring

/-- Theorem 4(i). Direct instantiation for equiprobable rows. -/
def uniform [Nonempty ι] (x : ι → ℝ) (h₁ : ∑ i, x i = 0)
    (h₂ : ∑ i, x i ^ 2 = Fintype.card ι * v) : Law ι v where
  w _ := (Fintype.card ι : ℝ)⁻¹
  x := x
  pos _ := by positivity
  total := by simp [Fintype.card_ne_zero]
  center := by rw [← mul_sum, h₁, mul_zero]
  moment := by
    rw [← mul_sum, h₂, inv_mul_cancel_left₀]
    exact_mod_cast Fintype.card_ne_zero

end CertifiedAttention.Bennett
