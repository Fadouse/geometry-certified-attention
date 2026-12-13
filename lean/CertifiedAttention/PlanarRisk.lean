module

public import CertifiedAttention.Planar
public import CertifiedAttention.Isotropic

/-!
# Uniform risk expansion and optimal direction on a four-by-four leaf

The hyperbolic comparison holds at all scales and yields a uniform fourth
order remainder. The optimal coefficient is attained at one explicit slope.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Planar
open Finset Real Oracle ProductGrid CertifiedAttention.Symmetric CertifiedAttention.Lattice

variable {x y u B : ℝ}

theorem hyperbolic (z : ℝ) : |z| ≤ |sinh z| ∧ |sinh z| ≤ |z| * cosh z := by
  rw [abs_sinh,← cosh_abs z]
  refine ⟨self_le_sinh_iff.mpr (abs_nonneg z),?_⟩
  rcases (abs_nonneg z).eq_or_lt with h|h
  · rw [← h]; simp
  · exact (sub_pos.mp (Grid.sinh_slope_pos h)).le

theorem compare {x y B : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |x^2 - y^2| ≤ 2 * |cosh x - cosh y| ∧
    2 * |cosh x - cosh y| ≤ |x^2-y^2| * cosh B := by
  let v := (x+y)/2
  let w := (x-y)/2
  have h₁ : cosh x = cosh v * cosh w + sinh v * sinh w :=
    by rw [← cosh_add,show v+w=x by unfold v w;ring]
  have h₂ : cosh y = cosh v * cosh w - sinh v * sinh w :=
    by rw [← cosh_sub,show v-w=y by unfold v w;ring]
  have hc : cosh v * cosh w ≤ cosh B := by
    have h : B ≤ |B| := le_abs_self _
    linarith [cosh_le_cosh.mpr (hx.trans h),cosh_le_cosh.mpr (hy.trans h)]
  have he : |x^2-y^2| = 4 * (|v| * |w|) := by
    rw [← abs_mul,show x^2-y^2 = 4*(v*w) by unfold v w;ring,abs_mul]
    norm_num
  have ha : 2 * |cosh x-cosh y| = 4 * (|sinh v| * |sinh w|) := by
    rw [show cosh x-cosh y = 2*(sinh v*sinh w) by linarith,abs_mul,abs_mul]
    norm_num; ring
  rw [he,ha]
  refine ⟨mul_le_mul_of_nonneg_left (mul_le_mul (hyperbolic v).1 (hyperbolic w).1
    (abs_nonneg _) (abs_nonneg _)) (by norm_num),?_⟩
  calc
    _ ≤ 4 * (|v| * cosh v * (|w| * cosh w)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (hyperbolic v).2 (hyperbolic w).2
        (abs_nonneg _) ((abs_nonneg _).trans (hyperbolic v).2)) (by norm_num)
    _ = 4 * (|v| * |w|) * (cosh v * cosh w) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)

theorem radius (hu : 0 ≤ u) (hn : x^2+y^2 = u^2) :
    |major x y/2| ≤ 2*u ∧ ∀ i, |proj x y i| ≤ 2*u := by
  have hx : |x| ≤ u := by nlinarith [sq_abs x,sq_nonneg y]
  have hy : |y| ≤ u := by nlinarith [sq_abs y,sq_nonneg x]
  have hm : major x y ≤ u := max_le hx hy
  have hp := (in_sector x y).1.trans (in_sector x y).2
  refine ⟨by rw [abs_of_nonneg (by positivity)]; linarith,fun i ↦ ?_⟩
  have h : proj x y i = x * mid (i 0) + y * mid (i 1) := by
    norm_num [proj,mid]; ring
  rw [h]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,two_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (mid_le _)).trans hx)
    ((mul_le_of_le_one_right (abs_nonneg _) (mid_le _)).trans hy)

def coefficient (x y : ℝ) := quadratic (major x y) (minor x y)
def value (x y : ℝ) := risk (proj x y) (major x y/2)

theorem nonneg (x y : ℝ) : 0 ≤ coefficient x y :=
  (show 0 ≤ major x y ^ 2/8 by positivity).trans (le_max_left _ _)

theorem bounds (hu : 0 ≤ u) (hn : x^2+y^2 = u^2) :
    coefficient x y / cosh (2*u) ≤ value x y ∧
    value x y ≤ coefficient x y * cosh (2*u) := by
  obtain ⟨ht,hi⟩ := radius hu hn
  have hp := zero_lt_one.trans_le (one_le_cosh (2*u))
  let D := ∑ i, cosh (proj x y i)
  have hlo : 16 ≤ D := by
    simpa only [sum_const,card_univ,count,nsmul_eq_mul,Nat.cast_ofNat,mul_one] using
      sum_le_sum (s:=univ) (fun i _ ↦ one_le_cosh (proj x y i))
  have hhi : D ≤ 16 * cosh (2*u) := by
    simpa only [sum_const,card_univ,count,nsmul_eq_mul,Nat.cast_ofNat] using
      sum_le_sum (s:=univ) (fun i _ ↦ cosh_le_cosh.mpr ((hi i).trans (le_abs_self _)))
  have hl := sum_le_sum (s:=univ) (fun i _ ↦ (compare (hi i) ht).1)
  have hh := sum_le_sum (s:=univ) (fun i _ ↦ (compare (hi i) ht).2)
  rw [← mul_sum,mean_loss] at hl
  rw [← mul_sum,← sum_mul,mean_loss] at hh
  have hc := nonneg x y
  change coefficient x y / cosh (2*u) ≤ deviation _ _ / D ∧
    deviation _ _ / D ≤ coefficient x y * cosh (2*u)
  have hd : 0 < D := by linarith
  rw [div_le_div_iff₀ hp hd,div_le_iff₀ hd]
  unfold deviation coefficient at *
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left hhi hc,mul_le_mul_of_nonneg_right hl hp.le]
  · nlinarith only [hh,mul_le_mul_of_nonneg_left hlo (mul_nonneg hc hp.le)]


theorem coefficient_bound (hn : x^2+y^2 = u^2) :
    coefficient x y ≤ sharp * u^2 := by
  simpa only [coefficient,Planar.norm,hn] using sharp_bound (major x y) (minor x y)

theorem coefficient_scale (hu : 0 ≤ u) (x y : ℝ) :
    coefficient (u*x) (u*y) = u^2 * coefficient x y := by
  simp only [coefficient,major,minor,abs_mul,abs_of_nonneg hu,
    ← mul_max_of_nonneg _ _ hu,← mul_min_of_nonneg _ _ hu,scale]

/-- Explicit uniform bound on the remainder, for both fixed and worst directions. -/
theorem remainder {c v : ℝ} (hu : 0 ≤ u) (h : u ≤ 1) (hc : 0 ≤ c)
    (hmax : c ≤ sharp * u^2)
    (hlo : c / cosh (2*u) ≤ v) (hhi : v ≤ c * cosh (2*u)) :
    |v-c| ≤ sharp * (cosh 2 - 1) * u^4 := by
  have hp := zero_lt_one.trans_le (one_le_cosh (2*u))
  have hd : 2-cosh (2*u) ≤ 1/cosh (2*u) := by
    rw [le_div_iff₀ hp]
    nlinarith [sq_nonneg (cosh (2*u) - 1)]
  have hl : c * (2-cosh (2*u)) ≤ v := by
    refine (mul_le_mul_of_nonneg_left hd hc).trans ?_
    rwa [← mul_div_assoc,mul_one]
  have ht : cosh (2*u) - 1 ≤ u^2 * (cosh 2 - 1) := by
    rw [cosh_remainder,cosh_remainder, mul_pow]
    have ha := psi_mono (show |2*u| ≤ (2:ℝ) by rw [abs_of_nonneg (by positivity)]; linarith)
    nlinarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg u)]
  calc
    _ ≤ c * (cosh (2*u)-1) := abs_le.mpr ⟨by linarith,by linarith⟩
    _ ≤ (sharp*u^2) * (u^2*(cosh 2-1)) :=
      mul_le_mul hmax ht (sub_nonneg.mpr (one_le_cosh _)) (hc.trans hmax)
    _ = _ := by ring

theorem uniform (hu : 0 ≤ u) (h : u ≤ 1) (hn : x^2+y^2 = 1) :
    |value (u*x) (u*y) - u^2 * coefficient x y| ≤ sharp * (cosh 2 - 1) * u^4 := by
  have he : (u*x)^2+(u*y)^2 = u^2 := by rw [mul_pow,mul_pow,← mul_add,hn,mul_one]
  rw [← coefficient_scale hu]
  exact remainder hu h (nonneg _ _) (coefficient_bound he) (bounds hu he).1 (bounds hu he).2

variable {o : ℕ} [NeZero o] {R M β : ℝ} {E Q : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem leaf_scores (R : ℝ) (o : ℕ) (q : Fin 2 → ℝ) :
    Grid.score (a:=4) (weights R q o 4) = proj (R*q 0/o) (R*q 1/o) := by
  funext i
  simp only [Grid.score, Fin.sum_univ_two,weights,proj,Nat.cast_ofNat,div_eq_mul_inv,mul_inv_rev]
  ring

theorem fixed (hm : 0 ≤ M) (e : E) (he : ‖e‖ = 1)
    (q : Fin 2 → ℝ) (node : Q → Finset (Rows 2 (o*4)))
    (hn : ∀ j, Coarse (layer 2 o 4) (node j))
    (id : Rows 2 o → Q) (hid : ∀ c, node (id c) = leaf 4 c) (R : ℝ) :
    IsLeast (NodeRisk.fixedErrors (o:=o) (a:=4) E R M q node)
      (M * value (R*q 0/o) (R*q 1/o)) := by
  have h := median (R*q 0/o) (R*q 1/o)
  rw [← leaf_scores] at h
  have hh := NodeRisk.fixed_query hm e he q node hn id hid h
  rwa [leaf_scores] at hh

/-- Worst-query error for the actual full-information model of Section 5.
The bounds and the explicit remainder are uniform in the number of leaves. -/
theorem worst (hr : 0 < R) (hm : 0 < M) (hb : 0 < β) (e : E) (he : ‖e‖ = 1)
    (node : Q → Finset (Rows 2 (o*4))) (hn : ∀ j, Coarse (layer 2 o 4) (node j))
    (id : Rows 2 o → Q) (hid : ∀ c, node (id c) = leaf 4 c) :
    let u := β / o
    let r := sInf (errors (o:=o) (a:=4) E R M β node) / M
    sharp * u^2 / cosh (2*u) ≤ r ∧ r ≤ sharp * u^2 * cosh (2*u) ∧
    (u ≤ 1 → |r - sharp * u^2| ≤ sharp * (cosh 2 - 1) * u^4) := by
  have ho : (0:ℝ) < o := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne o)
  let u := β / o
  let W := errors (o:=o) (a:=4) E R M β node
  have hu : 0 < u := div_pos hb ho
  have hi : M * (sharp * u^2 * cosh (2*u)) ∈ W := by
    intro q hq
    have hs : (R*q 0/o)^2 + (R*q 1/o)^2 = u^2 := by
      rw [Fin.sum_univ_two] at hq
      unfold u
      rw [div_pow,div_pow,div_pow,← add_div,mul_pow,mul_pow,← mul_add,hq]
    have hc := (bounds hu.le hs).2.trans
      (mul_le_mul_of_nonneg_right (coefficient_bound hs) (zero_le_one.trans (one_le_cosh _)))
    obtain ⟨D,hD⟩ := (fixed hm.le e he q node hn id hid R).1
    exact ⟨D,fun v hv ↦ (hD v hv).trans (mul_le_mul_of_nonneg_left hc hm.le)⟩
  have lo : M * (sharp * u^2 / cosh (2*u)) ∈ lowerBounds W := by
    obtain ⟨x,y,hs,_,_,_,hk⟩ := attain hu.le
    let q : Fin 2 → ℝ := ![x*o/R,y*o/R]
    have hq : R^2 * (∑ j, q j^2) = β^2 := by
      simp [q,Fin.sum_univ_two,div_pow,mul_pow]
      unfold u at hs
      rw [div_pow,eq_div_iff (by positivity)] at hs
      field_simp
      nlinarith only [hs]
    intro η hη
    have hc := (fixed hm.le e he q node hn id hid R).2 (hη q hq)
    rw [show R*q 0/o = x by simp [q];field_simp,show R*q 1/o = y by simp [q];field_simp] at hc
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hm.le) hc
    rw [← hk]
    exact (bounds hu.le hs).1
  have hl : sharp * u^2 / cosh (2*u) ≤ sInf W / M := by
    rw [le_div_iff₀ hm,mul_comm]
    exact le_csInf ⟨_,hi⟩ (fun _ h ↦ lo h)
  have hh : sInf W / M ≤ sharp * u^2 * cosh (2*u) := by
    rw [div_le_iff₀ hm,mul_comm _ M]
    exact csInf_le ⟨_,lo⟩ hi
  exact ⟨hl,hh,fun h ↦ remainder hu.le h (mul_nonneg positive.le (sq_nonneg _)) le_rfl hl hh⟩

end CertifiedAttention.Planar
