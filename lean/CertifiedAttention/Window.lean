module

public import CertifiedAttention.Lattice

/-!
# The cosine window on midpoint grids

The discrete cosine sum telescopes exactly. For a global Lipschitz bound
we use a within-box product estimate and vanishing at the first separating
face. The signs may change arbitrarily between boxes.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Window
open Finset Real CertifiedAttention.Lattice Node Hidden

def wave (x : ℝ) := cos (π/2*x)

theorem wave_abs (x : ℝ) : |wave x| ≤ 1 := abs_cos_le_one _

theorem wave_nonneg {x : ℝ} (h : |x| ≤ 1) : 0 ≤ wave x := by
  have hh : |π/2*x| ≤ π/2 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < π/2)]
    exact mul_le_of_le_one_right (by positivity) h
  exact cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [(abs_le.mp hh).1]) (abs_le.mp hh).2

theorem wave_lip (x y : ℝ) : |wave x - wave y| ≤ π/2 * |x-y| := by
  refine (abs_cos_sub_cos_le _ _).trans_eq ?_
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < π/2)]

theorem wave_face (x : ℝ) (h : |x| ≤ 1) : |wave x| ≤ π/2 * (1-|x|) := by
  have he : wave |x| = wave x := by
    unfold wave
    have hw : |π/2*x| = π/2*|x| := by rw [abs_mul, abs_of_pos (by positivity : 0 < π/2)]
    rw [← hw, cos_abs]
  have hw := wave_lip 1 |x|
  rw [he, abs_of_nonneg (sub_nonneg.mpr h), show wave 1 = 0 by simp [wave],
    zero_sub, abs_neg] at hw
  exact hw

theorem sum_wave (m : ℕ) [NeZero m] :
    (∑ i : Fin m, wave (mid i)) * sin (π / (2*m)) = 1 := by
  have hp : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  let a := π / (2*m)
  let F (i : ℕ) := sin ((2*i-m:ℝ)*a)
  have he (i : Fin m) : wave (mid i) * sin a = (F (i.val+1) - F i.val) / 2 := by
    have h₁ : (2*((i.val+1:ℕ):ℝ)-m)*a = π/2*mid i + a := by
      unfold a mid Grid.coord; push_cast; field_simp; ring
    have h₂ : (2*(i.val:ℝ)-m)*a = π/2*mid i - a := by
      unfold a mid Grid.coord; field_simp; ring
    dsimp only [F]
    rw [h₁,h₂,sin_add,sin_sub,wave]; ring
  change _ * sin a = 1
  rw [sum_mul]
  simp only [he, ← sum_div]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ F (i+1)-F i), sum_range_sub]
  have h₁ : (2*(m:ℝ)-m)*a = π/2 := by unfold a; field_simp; ring
  have h₂ : (2*((0:ℕ):ℝ)-m)*a = -(π/2) := by unfold a; push_cast; field_simp; ring
  dsimp only [F]
  rw [h₁,h₂,sin_neg,sin_pi_div_two]
  norm_num

theorem sum_lower (m : ℕ) [NeZero m] :
    (m:ℝ) * (2/π) ≤ ∑ i : Fin m, wave (mid i) := by
  have hp : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have h : 0 ≤ ∑ i : Fin m, wave (mid i) :=
    sum_nonneg fun i _ ↦ wave_nonneg (mid_le i)
  have hl := mul_le_mul_of_nonneg_left (sin_le (by positivity : 0 ≤ π/(2*m))) h
  rw [sum_wave] at hl
  apply le_of_mul_le_mul_right _ (by positivity : 0 < π/(2*m))
  exact le_trans (le_of_eq (by field_simp)) hl

variable {I : Type*} [Fintype I]

def profile (y : I → ℝ) := ∏ i, wave (y i)

theorem profile_nonneg {y : I → ℝ} (h : ∀ i, |y i| ≤ 1) : 0 ≤ profile y :=
  prod_nonneg fun i _ ↦ wave_nonneg (h i)

omit [Fintype I] in
theorem product_cap (y : I → ℝ) (S : Finset I) : |∏ i ∈ S, wave (y i)| ≤ 1 := by
  rw [abs_prod]
  exact prod_le_one₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ wave_abs _)

theorem profile_cap (y : I → ℝ) : |profile y| ≤ 1 := product_cap _ _

theorem profile_face {y : I → ℝ} (h : ∀ i, |y i| ≤ 1) (j : I) :
    |profile y| ≤ π/2 * (1-|y j|) := by
  classical
  rw [profile, ← mul_prod_erase _ _ (mem_univ j), abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (product_cap _ _)).trans (wave_face _ (h j))

omit [Fintype I] in
theorem product_diff (x y : I → ℝ) (S : Finset I) :
    |(∏ i ∈ S, wave (x i)) - (∏ i ∈ S, wave (y i))| ≤ π/2 * ∑ i ∈ S, |x i-y i| := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi h =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi, mul_add]
    let a := ∏ j ∈ S, wave (x j)
    let b := ∏ j ∈ S, wave (y j)
    change |wave (x i) * a - wave (y i) * b| ≤ _
    rw [show wave (x i) * a - wave (y i) * b =
      (wave (x i)-wave (y i))*a + wave (y i)*(a-b) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (product_cap _ _)).trans (wave_lip _ _)
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (wave_abs _)).trans h

def gap (a b : I → ℕ) (x y : I → ℝ) (i : I) :=
  |(2*(a i:ℝ) + x i) - (2*(b i:ℝ) + y i)|

theorem separation {u v : ℕ} (h : u ≠ v) (x y : ℝ) :
    1 - |x| + (1 - |y|) ≤ |(2*(u:ℝ) + x) - (2*(v:ℝ) + y)| := by
  rcases lt_or_gt_of_ne h with h|h
  · have h' : (u:ℝ)+1 ≤ v := by exact_mod_cast h
    exact le_trans (by linarith [le_abs_self x,neg_le_abs y]) (neg_le_abs _)
  · have h' : (v:ℝ)+1 ≤ u := by exact_mod_cast h
    exact le_trans (by linarith [neg_le_abs x,le_abs_self y]) (le_abs_self _)

theorem signed_diff (x y : I → ℝ) (a b : I → ℕ) (α β : ℝ)
    (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1)
    (ha : |α| = 1) (hb : |β| = 1) (he : a = b → α = β) :
    |α * profile x - β * profile y| ≤ π/2 * ∑ i, gap a b x y i := by
  by_cases h : a = b
  · subst b
    rw [he rfl, ← mul_sub, abs_mul, hb, one_mul]
    simpa only [profile, gap, add_sub_add_left_eq_sub] using product_diff x y univ
  · obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,ha,hb,one_mul,one_mul]
    refine (add_le_add (profile_face hx j) (profile_face hy j)).trans ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left ((separation hj _ _).trans
      (single_le_sum (f := gap a b x y) (fun _ _ ↦ abs_nonneg _) (mem_univ j))) (by positivity)

end CertifiedAttention.Window
