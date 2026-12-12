module

public import CertifiedAttention.Moments

/-!
# Theorem 12(b.iv) · Eq. (30)

An intrinsic product grid has `a` points per axis in a leaf and `g` per axis globally.
Coordinates are centered odd offsets `2i + 1 − a`; the score coefficients absorb the physical
scale `R/g`.
-/

@[expose] public section
noncomputable section
namespace CertifiedAttention.Grid
open Finset Real Node
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Theorem 12(b.iv), Eq. (30). Reindex a uniform average along a bijection. -/
theorem avg_equiv (e : I ≃ J) (f : J → ℝ) : avg (fun i ↦ f (e i)) = avg f := by
  rw [avg, avg, e.sum_comp, Fintype.card_congr e]

/-- Theorem 12(b.iv), Eq. (30). A uniform product average factors into iterated finite averages. -/
theorem avg_product (f : I × J → ℝ) : avg f = avg (fun i ↦ avg (fun j ↦ f (i,j))) := by
  simp only [avg, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← sum_div]
  ring

/-- Theorem 12(b.iv), Eq. (30). The centered coordinate contributes no mixed moment on a product
grid. -/
theorem independent_variance [Nonempty I] [Nonempty J] (x : I → ℝ) (y : J → ℝ)
    (h : avg y = 0) :
    avg (fun p : I × J ↦ (x p.1 + y p.2) ^ 2) = avg (fun i ↦ x i ^ 2) + avg (fun j ↦ y j ^ 2) := by
  rw [avg_product]
  simp only [add_sq, avg_add, avg_const, avg_mul, h, mul_zero, add_zero]

variable {a d : ℕ}

def coord (i : Fin a) := 2 * (i.val : ℝ) + 1 - a

def score (q : Fin d → ℝ) (i : Fin d → Fin a) := ∑ j, q j * coord (i j)

def flip (d a : ℕ) : Equiv.Perm (Fin d → Fin a) := Equiv.piCongrRight (fun _ ↦ Fin.revPerm)

/-- Theorem 12(b.iv), Eq. (30). Reversing a coordinate negates its centered offset. -/
theorem coord_rev (i : Fin a) : coord i.rev = -coord i := by
  have hi : i.val + 1 ≤ a := i.isLt
  rw [coord, coord, Fin.val_rev, Nat.cast_sub hi, Nat.cast_add, Nat.cast_one]
  ring

/-- Theorem 12(b.iv), Eq. (30). Reflecting all axes negates the centered leaf score. -/
theorem score_flip (q : Fin d → ℝ) (i : Fin d → Fin a) : score q (flip d a i) = -score q i := by
  unfold score
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  change q j * coord (i j).rev = _
  rw [coord_rev, mul_neg]

/-- Theorem 12(b.iv), Eq. (30). The score on a product leaf has uniform mean zero. -/
theorem centered (a : ℕ) (q : Fin d → ℝ) : avg (score (a := a) q) = 0 := by
  have h := avg_equiv (flip d a) (score q)
  simp only [score_flip, avg, sum_neg_distrib, neg_div] at h
  unfold avg; linarith

/-- Theorem 12(b.iv), Eq. (30). A discrete antiderivative avoids any asymptotic summation formula. -/
theorem coord_variance (a : ℕ) [NeZero a] :
    avg (fun i : Fin a ↦ coord i ^ 2) = ((a : ℝ) ^ 2 - 1) / 3 := by
  let f (i : ℕ) := (2 * (i : ℝ) + 1 - a) ^ 2
  let F (i : ℕ) := (i : ℝ) * ((4 * (i : ℝ) ^ 2 - 1) / 3 - 2 * a * i + (a : ℝ) ^ 2)
  have hs (i : ℕ) : f i = F (i + 1) - F i := by
    unfold f F; push_cast; ring
  have hp : (0 : ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne a)
  rw [avg, Fintype.card_fin]
  change (∑ i : Fin a, f i.val) / (a : ℝ) = _
  rw [Fin.sum_univ_eq_sum_range f]
  simp only [hs, sum_range_sub]
  unfold F; push_cast; field_simp; ring

/-- Theorem 12(b.iv), Eq. (30). Separate the first grid coordinate from the remaining coordinates. -/
theorem score_cons (q : Fin (d + 1) → ℝ) (p : Fin a × (Fin d → Fin a)) :
    score q (Fin.consEquiv (fun _ ↦ Fin a) p) = q 0 * coord p.1 +
      score (fun i ↦ q i.succ) p.2 := by
  rcases p with ⟨i, j⟩
  simp [score, Fin.sum_univ_succ, Fin.consEquiv]

/-- Theorem 12(b.iv), Eq. (30). Induction gives the exact product-grid variance in every direction. -/
theorem score_variance (a : ℕ) [NeZero a] (q : Fin d → ℝ) :
    avg (fun i : Fin d → Fin a ↦ score q i ^ 2) =
      (((a : ℝ) ^ 2 - 1) / 3) * ∑ j, q j ^ 2 := by
  induction d with
  | zero => simp [score, avg_const]
  | succ d ih =>
    rw [← avg_equiv (Fin.consEquiv (fun _ : Fin (d + 1) ↦ Fin a))]
    simp only [score_cons]
    rw [independent_variance (fun i ↦ q 0 * coord i) (score (fun i ↦ q i.succ)) (centered a _),
      ih, Fin.sum_univ_succ (fun j ↦ q j ^ 2)]
    simp only [mul_pow, avg_mul, coord_variance]
    ring

/-- Theorem 12(b.iv), Eq. (30). `q` is the query restricted to the lattice directions. In
particular, normal components in the ambient space do not enter `β`. -/
theorem leaf_variance (a : ℕ) [NeZero a] (q : Fin d → ℝ) {R g β : ℝ} (hg : 0 < g)
    (hb : β ^ 2 = R ^ 2 * ∑ j, q j ^ 2) :
    rms (score (a := a) (fun j ↦ R / g * q j)) ^ 2 =
      β ^ 2 / 3 * (1 - 1 / (a : ℝ) ^ 2) * ((a : ℝ) / g) ^ 2 := by
  rw [rms_sq, score_variance, hb]
  simp only [mul_pow, ← mul_sum]
  have ha : (0 : ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne a)
  field_simp

/-- Theorem 12(b.iv), Eq. (30). At least two points per axis give the lower factor `1/2`. -/
theorem leaf_lower {a β g σ : ℝ} (ha : 2 ≤ a) (hs : 0 ≤ σ)
    (hv : σ ^ 2 = β ^ 2 / 3 * (1 - 1 / a ^ 2) * (a / g) ^ 2) : β / 2 * (a / g) ≤ σ := by
  have ha' : 4 ≤ a ^ 2 := by nlinarith
  have hu : 1 / a ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) ha'
  have he : (β / 2 * (a / g)) ^ 2 ≤ σ ^ 2 := by
    rw [hv]
    have hb' : β ^ 2 / 4 ≤ β ^ 2 / 3 * (1 - 1 / a ^ 2) := by
      linarith [mul_le_mul_of_nonneg_left hu (sq_nonneg β)]
    rw [mul_pow, div_pow]
    exact mul_le_mul_of_nonneg_right (by norm_num at hb' ⊢; exact hb') (sq_nonneg _)
  exact le_of_sq_le_sq he hs

end CertifiedAttention.Grid
