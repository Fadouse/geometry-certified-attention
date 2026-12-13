module

public import CertifiedAttention.NodeRisk

/-!
# The median and its quadratic loss on the four-by-four leaf

Reduce the sixteen projections to eight antipodal pairs. In the sector
x ≥ y ≥ 0 the median is x/2. Only one pair of entries exchanges places
when the slope crosses 1/3.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Planar
open Finset Real Grid CertifiedAttention.Lattice CertifiedAttention.Symmetric

abbrev Plane := Rows 2 4

def proj (x y : ℝ) (i : Plane) := (x * coord (i 0) + y * coord (i 1)) / 4

theorem count : Fintype.card Plane = 16 := by simp [Plane,Rows]

def pair (f : ℝ → ℝ) (x y : ℝ) := f ((x-y)/4) + f ((x+y)/4)

theorem row (f : ℝ → ℝ) (x y : ℝ) :
    ∑ i : Fin 4, f ((x + y * coord i)/4) = pair f x y + pair f x (3*y) := by
  rw [Fin.sum_univ_four]
  norm_num [coord,pair]
  ring_nf

theorem paired (f : ℝ → ℝ) (hf : ∀ z, f (-z) = f z) (x y : ℝ) :
    ∑ i, f (proj x y i) =
      2 * (pair f x y + pair f x (3*y) + pair f (3*x) y + pair f (3*x) (3*y)) := by
  have ha (v w : ℝ) : pair f (-v) w = pair f v w := by
    rw [pair,pair,show (-v-w)/4 = -((v+w)/4) by ring,
      show (-v+w)/4 = -((v-w)/4) by ring,hf,hf,add_comm]
  have he : (∑ i, f (proj x y i)) =
      ∑ i : Fin 4, ∑ j : Fin 4, f ((x * coord i + y * coord j)/4) := by
    rw [← Fintype.sum_prod_type' (fun i j ↦ f ((x * coord i + y * coord j)/4))]
    exact Fintype.sum_equiv (finTwoArrowEquiv (Fin 4)) _ _ (fun _ ↦ rfl)
  rw [he]
  simp only [row]
  rw [Fin.sum_univ_four]
  norm_num [coord,ha]
  ring_nf

def major (x y : ℝ) := max |x| |y|
def minor (x y : ℝ) := min |x| |y|

theorem sector (f : ℝ → ℝ) (hf : ∀ z, f (-z) = f z) (x y : ℝ) :
    ∑ i, f (proj x y i) = ∑ i, f (proj (major x y) (minor x y) i) := by
  have sym (a b : ℝ) : pair f a b = pair f b a := by
    rw [pair,pair,show (a-b)/4 = -((b-a)/4) by ring,hf,add_comm a b]
  have neg (a b : ℝ) : pair f a (-b) = pair f a b := by simp [pair,sub_eq_add_neg,add_comm]
  have hab (a b : ℝ) : pair f |a| |b| = pair f a b := by
    rcases le_total 0 a with h|h <;> rcases le_total 0 b with k|k
    · rw [abs_of_nonneg h,abs_of_nonneg k]
    · rw [abs_of_nonneg h,abs_of_nonpos k,neg]
    · rw [abs_of_nonpos h,abs_of_nonneg k,sym,neg,sym]
    · rw [abs_of_nonpos h,abs_of_nonpos k,neg,sym,neg,sym]
  rw [paired f hf,paired f hf]
  have ht (z : ℝ) : 3 * |z| = |3*z| := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
  unfold major minor
  rcases le_total |x| |y| with h|h
  · simp only [max_eq_right h,min_eq_left h,ht,hab]
    rw [sym y x,sym y (3*x),sym (3*y) x,sym (3*y) (3*x)]
    ring
  · simp only [max_eq_left h,min_eq_right h,ht,hab]

def splitSum (f : ℝ → ℝ) (x y : ℝ) :=
  (f ((x-y)/4) + f ((3*x-y)/4)) + (f ((x+y)/4) + f ((3*x+y)/4)) +
  (f ((x-3*y)/4) + f ((3*x+3*y)/4)) + (f ((x+3*y)/4) + f ((3*x-3*y)/4))

theorem split_even (f : ℝ → ℝ) (hf : ∀ z, f (-z) = f z) (x y : ℝ) :
    ∑ i, f (proj x y i) = 2 * splitSum f x y := by
  rw [paired f hf]
  unfold splitSum pair
  ring

variable {x y : ℝ}

def brackets (t u v : ℝ) := |u| ≤ t ∧ t ≤ |v|

theorem order (hy : 0 ≤ y) (h : y ≤ x) :
    brackets (x/2) ((x-y)/4) ((3*x-y)/4) ∧
    brackets (x/2) ((x+y)/4) ((3*x+y)/4) ∧
    brackets (x/2) ((x-3*y)/4) ((3*x+3*y)/4) ∧
    ((3*y ≤ x ∧ brackets (x/2) ((x+3*y)/4) ((3*x-3*y)/4)) ∨
     (x ≤ 3*y ∧ brackets (x/2) ((3*x-3*y)/4) ((x+3*y)/4))) := by
  have helper (a b : ℝ) (ha : -(2*x) ≤ a) (hb : a ≤ 2*x) (hc : 2*x ≤ b) :
      brackets (x/2) (a/4) (b/4) :=
    ⟨abs_le.mpr ⟨by linarith,by linarith⟩, le_trans (by linarith : x/2 ≤ b/4) (le_abs_self _)⟩
  refine ⟨helper _ _ (by linarith) (by linarith) (by linarith),
    helper _ _ (by linarith) (by linarith) (by linarith),
    helper _ _ (by linarith) (by linarith) (by linarith),?_⟩
  rcases le_total (3*y) x with k|k
  · exact .inl ⟨k,helper _ _ (by linarith) (by linarith) (by linarith)⟩
  · exact .inr ⟨k,helper _ _ (by linarith) (by linarith) (by linarith)⟩

theorem in_sector (x y : ℝ) : 0 ≤ minor x y ∧ minor x y ≤ major x y :=
  ⟨le_min (abs_nonneg _) (abs_nonneg _),min_le_max⟩

theorem half_count (x y : ℝ) (p : ℝ → Prop) [DecidablePred p]
    (h : ∀ u v : ℝ, u ≤ major x y / 2 → major x y / 2 ≤ v → ¬(p u ∧ p v)) :
    2 * #{i | p |proj x y i|} ≤ Fintype.card Plane := by
  let f := fun z : ℝ ↦ if p |z| then (1:ℝ) else -1
  have hf (z) : f (-z) = f z := by simp [f]
  have both (u v : ℝ) (hb : brackets (major x y / 2) u v) : f u + f v ≤ 0 := by
    have hh := h _ _ hb.1 hb.2
    unfold f
    split_ifs <;> norm_num
    exact hh ⟨by assumption,by assumption⟩
  have hb : ∑ i, f (proj x y i) ≤ 0 := by
    rw [sector _ hf,split_even _ hf,splitSum]
    obtain ⟨h₁,h₂,h₃,h₄⟩ := order (in_sector x y).1 (in_sector x y).2
    rcases h₄ with ⟨_,h₄⟩|⟨_,h₄⟩ <;>
      linarith only [both _ _ h₁,both _ _ h₂,both _ _ h₃,both _ _ h₄]
  unfold f at hb
  rw [count_sign (fun i ↦ p |proj x y i|),sub_nonpos] at hb
  exact_mod_cast hb

theorem median (x y : ℝ) : Median (proj x y) (major x y / 2) := by
  have hx := (in_sector x y).1.trans (in_sector x y).2
  refine ⟨by positivity,half_count x y (· < major x y / 2) ?_,
    half_count x y (major x y / 2 < ·) ?_⟩
  · exact fun _ _ _ hv h ↦ (not_lt.mpr hv) h.2
  · exact fun _ _ hu _ h ↦ (not_lt.mpr hu) h.1

def quadratic (x y : ℝ) := max (x^2/8) ((x^2+3*x*y)/16)

theorem pair_loss {u v t : ℝ} (h : brackets t u v) :
    |u^2-t^2| + |v^2-t^2| = v^2-u^2 := by
  have ht := le_trans (abs_nonneg _) h.1
  have hu := sq_le_sq.mpr (h.1.trans_eq (abs_of_nonneg ht).symm)
  have hv := sq_le_sq.mpr ((abs_of_nonneg ht).le.trans h.2)
  rw [abs_of_nonpos (sub_nonpos.mpr hu),abs_of_nonneg (sub_nonneg.mpr hv)]
  ring

theorem sum_squares (hy : 0 ≤ y) (h : y ≤ x) :
    (∑ i, |proj x y i ^ 2 - (x/2)^2|) = 32 * quadratic x y := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := order hy h
  have hx := hy.trans h
  rw [split_even (fun z ↦ |z^2 - (x/2)^2|) (by simp) x y]
  dsimp only [splitSum,quadratic]
  rw [pair_loss h₁,pair_loss h₂,pair_loss h₃]
  rcases h₄ with ⟨k,h₄⟩|⟨k,h₄⟩
  · rw [pair_loss h₄,max_eq_left (by nlinarith [mul_le_mul_of_nonneg_left k hx])]
    ring
  · rw [add_comm |((x+3*y)/4)^2-(x/2)^2|,pair_loss h₄,
      max_eq_right (by nlinarith [mul_le_mul_of_nonneg_left k hx])]
    ring

theorem mean_loss (x y : ℝ) :
    (∑ i, |proj x y i ^ 2 - (major x y/2)^2|) = 32 * quadratic (major x y) (minor x y) := by
  rw [sector (fun z ↦ |z^2-(major x y/2)^2|) (by simp) x y]
  exact sum_squares (in_sector x y).1 (in_sector x y).2

def slope := (√10 - 1)/3
def sharp := (1+√10)/32

theorem roots : 3 < √10 ∧ √10 < 4 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10)
  constructor <;> nlinarith [Real.sqrt_nonneg (10:ℝ)]

theorem positive : 0 < sharp := by unfold sharp; positivity

theorem square_identity (x y : ℝ) :
    sharp * (x^2+y^2) - (x^2+3*x*y)/16 = (1+√10)/32 * (slope*x-y)^2 := by
  have h : (√10)^2 = 10 := Real.sq_sqrt (by norm_num)
  have h' : (√10)^3 = 10*√10 := by rw [pow_succ,h]
  unfold sharp slope
  ring_nf
  rw [h,h']
  ring

theorem sharp_bound (x y : ℝ) : quadratic x y ≤ sharp * (x^2+y^2) := by
  unfold quadratic
  apply max_le
  · have hh : 1/8 ≤ sharp := by unfold sharp; linarith [roots.1]
    nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg x),
      mul_nonneg positive.le (sq_nonneg y)]
  · rw [← sub_nonneg,square_identity]
    positivity

theorem norm (x y : ℝ) : major x y ^ 2 + minor x y ^ 2 = x^2+y^2 := by
  unfold major minor
  rcases le_total |x| |y| with h|h
  · rw [max_eq_right h,min_eq_left h,sq_abs,sq_abs,add_comm]
  · rw [max_eq_left h,min_eq_right h,sq_abs,sq_abs]

theorem scale (u x y : ℝ) :
    quadratic (u*x) (u*y) = u^2 * quadratic x y := by
  rw [quadratic,quadratic,mul_max_of_nonneg _ _ (sq_nonneg u)]
  congr 1 <;> ring

theorem attain {u : ℝ} (hu : 0 ≤ u) :
    ∃ x y : ℝ, x^2+y^2 = u^2 ∧ 0 ≤ y ∧ y ≤ x ∧ y = slope*x ∧
      quadratic (major x y) (minor x y) = sharp * u^2 := by
  let x := u / √(1+slope^2)
  have hx : 0 ≤ x := by unfold x; positivity
  have hs : 0 ≤ slope := by unfold slope; linarith [roots.1]
  have hs' : slope ≤ 1 := by unfold slope; linarith [roots.2]
  have hy := mul_nonneg hs hx
  have hk := mul_le_of_le_one_left hx hs'
  have hn : x^2+(slope*x)^2 = u^2 := by
    rw [mul_pow,← one_add_mul (slope^2)]
    unfold x
    rw [div_pow,sq_sqrt (by positivity)]
    field_simp
  refine ⟨x,slope*x,hn,hy,hk,rfl,?_⟩
  rw [major,minor,abs_of_nonneg hx,abs_of_nonneg hy,max_eq_left hk,min_eq_right hk,← hn]
  refine le_antisymm (sharp_bound _ _) (le_trans ?_ (le_max_right _ _))
  rw [← sub_nonpos,square_identity,sub_self]
  simp

end CertifiedAttention.Planar
