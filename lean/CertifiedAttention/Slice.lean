module

public import CertifiedAttention.NodeRisk
public import CertifiedAttention.SinhRatio

/-!
# A finite bound for the median decoder

Along each coordinate line, clipped cosh sums are smallest on a centred
consecutive run. The same clipping level works on every parallel line.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Slice
open Finset Real Grid CertifiedAttention.Lattice
variable {a d k : ℕ}

def z (n : ℕ) (x : ℝ) := ∑ i : Fin n, cosh (x * coord i)

theorem z_exp (n : ℕ) (x : ℝ) : z n x = ∑ i : Fin n, exp (x * coord i) := by
  have e := Equiv.sum_comp (Fin.revPerm (n:=n)) (fun i ↦ exp (x * coord i))
  simp only [Fin.revPerm_apply, coord_rev, mul_neg] at e
  simp only [z, cosh_eq, ← sum_div, sum_add_distrib, e]
  ring

theorem telescope (n : ℕ) (x : ℝ) : z n x * sinh x = sinh (n*x) := by
  rw [z_exp,uniform_telescope]

theorem z_abs (n : ℕ) (x : ℝ) : z n |x| = z n x := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  · simp [abs_of_nonpos h,z,neg_mul,cosh_neg]

theorem step (n : ℕ) (x : ℝ) :
    cosh (n*x) ≤ z (n+1) x - z n x ∧
    z (n+1) x - z n x ≤ cosh (↑(n+1:ℕ)*x) := by
  suffices aux : ∀ t : ℝ, 0 ≤ t → cosh (n*t) ≤ z (n+1) t - z n t ∧
      z (n+1) t - z n t ≤ cosh (↑(n+1:ℕ)*t) by
    have eq (i : ℕ) : cosh (i*|x|) = cosh (i*x) := by
      rw [← cosh_abs (i*x),abs_mul,Nat.abs_cast]
    simpa only [z_abs,eq] using aux |x| (abs_nonneg x)
  intro t ht
  rcases ht.eq_or_lt with rfl|h
  · simp [z]
  have hp := sinh_pos_iff.mpr h
  have lo : 0 ≤ sinh (n*t) * (cosh t - 1) :=
    mul_nonneg (sinh_nonneg_iff.mpr (by positivity)) (sub_nonneg.mpr (one_le_cosh _))
  have hi : 0 ≤ sinh (↑(n+1:ℕ)*t) * (cosh t - 1) :=
    mul_nonneg (sinh_nonneg_iff.mpr (by positivity)) (sub_nonneg.mpr (one_le_cosh _))
  have h₁ : sinh (↑(n+1:ℕ)*t) = sinh (n*t)*cosh t + cosh (n*t)*sinh t := by
    rw [← sinh_add,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  have h₂ : sinh (n*t) = sinh (↑(n+1:ℕ)*t)*cosh t - cosh (↑(n+1:ℕ)*t)*sinh t := by
    rw [← sinh_sub,show ↑(n+1:ℕ)*t - t = n*t by push_cast;ring]
  constructor <;> apply le_of_mul_le_mul_right _ hp <;>
    rw [sub_mul,telescope,telescope] <;> linarith

theorem support (k m : ℕ) (x : ℝ) :
    z m x + ((k:ℝ)-m) * cosh (m*x) ≤ z k x := by
  have mono : Monotone (fun i : ℕ ↦ cosh (i*x)) := by
    intro i j hij
    apply cosh_le_cosh.mpr
    rw [abs_mul,abs_mul, Nat.abs_cast, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (abs_nonneg _)
  rcases le_total m k with h|h
  · induction k, h using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hh := (mono hk).trans (step k x).1
      push_cast
      linarith
  · obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le h
    clear h
    induction r generalizing k with
    | zero => simp [hr]
    | succ r ih =>
      have hm : k+1 ≤ m := by omega
      have hh := (step k x).2.trans (mono hm)
      have ha := ih (k+1) (by omega)
      push_cast at ha
      linarith

theorem double (m : ℕ) (x : ℝ) : z (2*m) x = 2 * z m x * cosh (m*x) := by
  by_cases hx : x = 0
  · simp [hx,z]
  apply mul_right_cancel₀ (sinh_ne_zero.mpr hx)
  rw [telescope, Nat.cast_mul, Nat.cast_ofNat, mul_assoc, sinh_two_mul, ← telescope]
  ring


/-- Selecting a subset can only increase the separation of each pair
of ordered points compared with a consecutive run. -/
theorem separation (f : Fin k ↪o Fin a) (i j : Fin k) :
    |coord i - coord j| ≤ |coord (f i) - coord (f j)| := by
  have hg : Monotone (fun r : Fin k ↦ ((f r).val:ℝ) - r.val) := by
    cases k with
    | zero => intro r; exact r.elim0
    | succ n =>
      apply Fin.monotone_iff_le_succ.mpr
      intro r
      have he : ((f r.castSucc).val:ℝ)+1 ≤ (f r.succ).val := by
        exact_mod_cast (show (f r.castSucc).val+1 ≤ (f r.succ).val from
          f.strictMono (Fin.castSucc_lt_succ))
      simp only [Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one]
      linarith
  have hh (p q : Fin k) (h : p ≤ q) : coord q - coord p ≤ coord (f q) - coord (f p) := by
    unfold coord
    linarith [hg h]
  have he (p q : Fin k) (h : p ≤ q) : coord p ≤ coord q := by
    unfold coord
    linarith [show (p.val:ℝ) ≤ q.val by exact_mod_cast h]
  rcases le_total j i with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (he _ _ h))]
    exact (hh _ _ h).trans (le_abs_self _)
  · rw [abs_sub_comm,abs_sub_comm (coord (f i)),abs_of_nonneg (sub_nonneg.mpr (he _ _ h))]
    exact (hh _ _ h).trans (le_abs_self _)

theorem pair (x y r : ℝ) (h : |r| ≤ |(x-y)/2|) :
    2 * cosh r ≤ cosh x + cosh y := by
  have hp := cosh_pos ((x-y)/2)
  have he : cosh x + cosh y = 2 * cosh ((x+y)/2) * cosh ((x-y)/2) := by
    have ha := cosh_add ((x+y)/2) ((x-y)/2)
    have hb := cosh_sub ((x+y)/2) ((x-y)/2)
    rw [show (x+y)/2+(x-y)/2=x by ring] at ha
    rw [show (x+y)/2-(x-y)/2=y by ring] at hb
    linarith
  rw [he]
  nlinarith [cosh_le_cosh.mpr h,one_le_cosh ((x+y)/2)]

theorem consecutive (x b : ℝ) (S : Finset (Fin a)) :
    z S.card x ≤ ∑ i ∈ S, cosh (b+x*coord i) := by
  let f := S.orderEmbOfFin rfl
  let y := fun i ↦ b+x*coord (f i)
  have hp (i : Fin S.card) : 2 * cosh (x * coord i) ≤ cosh (y i) + cosh (y i.rev) := by
    apply pair
    have h := separation f i i.rev
    rw [coord_rev,sub_neg_eq_add,← two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
    rw [show (y i-y i.rev)/2 = x * (coord (f i)-coord (f i.rev))/2 by unfold y; ring,
      abs_div,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [mul_le_mul_of_nonneg_left h (abs_nonneg x)]
  have h := sum_le_sum (s:=univ) (fun i _ ↦ hp i)
  have hs : ∑ i, cosh (y i) = ∑ j ∈ S, cosh (b + x * coord j) := by
    rw [← S.sum_attach]
    exact Equiv.sum_comp (S.orderIsoOfFin rfl).toEquiv
      (fun j : S ↦ cosh (b+x*coord j.val))
  have hr := Equiv.sum_comp (Fin.revPerm (n:=S.card)) (fun i ↦ cosh (y i))
  simp only [Fin.revPerm_apply] at hr
  rw [← mul_sum,sum_add_distrib,hr,hs] at h
  unfold z
  linarith

/-- Use the same comparison value in each translated fibre. -/
theorem line (m : ℕ) (x b : ℝ) :
    let level := cosh (m*x)
    let y := fun i : Fin (2*m) ↦ cosh (b + x*coord i)
    (∑ i, |y i - level|) ≤ (∑ i, y i) - 2*z m x := by
  intro level y
  let S := univ.filter (fun i ↦ y i < level)
  have hl : z m x + ((S.card:ℝ)-m) * level ≤ ∑ i ∈ S, y i :=
    (support _ _ _).trans (consecutive x b S)
  have eq (i : Fin (2*m)) :
      |y i - level| = y i - level + 2 * (if y i < level then level-y i else 0) := by
    split
    next h => rw [abs_of_neg (sub_neg.mpr h)];ring
    next h => rw [abs_of_nonneg (sub_nonneg.mpr (not_lt.mp h))];ring
  simp only [eq,sum_add_distrib,← mul_sum,← sum_filter,sum_sub_distrib,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  unfold S at hl
  linarith


open CertifiedAttention.Symmetric (Median deviation risk witness even_mass)

/-- A median minimizes absolute loss, even when rows tie at the median. -/
theorem median_le {T : Type*} [Fintype T] (x : T → ℝ) {t : ℝ} (ht : Median x t)
    (c : ℝ) : deviation x t ≤ ∑ i, |cosh (x i) - c| := by
  obtain ⟨w,hw,hz,he⟩ := witness x ht
  have h : deviation x t = ∑ i, w |x i| * (cosh (x i) - c) := by
    simp only [deviation,← he,mul_sub,sum_sub_distrib,← sum_mul,hz,zero_mul]
  rw [h]
  exact sum_le_sum fun i _ ↦ (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hw _))

/-- Sum the finite line inequality over all fibres parallel to axis 0. -/
theorem summed (m : ℕ) (q : Fin (d+1) → ℝ) :
    let x := score (a:=2*m) q
    (∑ i, |cosh (x i) - cosh (m*q 0)|) ≤ (∑ i, cosh (x i)) -
      (Fintype.card (Rows d (2*m)):ℝ) * (2*z m (q 0)) := by
  intro x
  let e := Fin.consEquiv (fun _ : Fin (d+1) ↦ Fin (2*m))
  have h := sum_le_sum (s:=univ) (fun i : Rows d (2*m) ↦ fun _ ↦
    line m (q 0) (score (fun j ↦ q j.succ) i))
  dsimp only at h
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at h
  rw [← e.sum_comp (fun i ↦ |cosh (x i) - cosh (m*q 0)|),
      ← e.sum_comp (fun i ↦ cosh (x i)),Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [x,e,score_cons,add_comm (q 0 * _)]
  rw [sum_comm,sum_comm (s:=univ) (t:=univ) (f:=fun i j ↦ cosh
    (score (fun l ↦ q l.succ) j + q 0 * coord i))]
  exact h

/-- The exact mass factors at the split of the first axis. -/
theorem factor (m : ℕ) (q : Fin (d+1) → ℝ) :
    (∑ i : Rows (d+1) (2*m), cosh (score q i)) =
      2*z m (q 0)*cosh (m*q 0) *
        ∑ i : Rows d (2*m), exp (score (fun j ↦ q j.succ) i) := by
  let e := Fin.consEquiv (fun _ : Fin (d+1) ↦ Fin (2*m))
  rw [← even_mass (score q) (flip _ _) (score_flip q),
    CertifiedAttention.Symmetric.mass,← e.sum_comp,Fintype.sum_prod_type,← double, z_exp]
  simp only [e,score_cons,exp_add,← mul_sum,← sum_mul]

def exponent (m : ℕ) (q : Fin (d+1) → ℝ) : ℝ :=
  (m*q 0)^2/2 + ((2*m:ℝ)^2-1) * (∑ i : Fin d, q i.succ ^ 2)/6

theorem mass_bound (m : ℕ) [NeZero m] (q : Fin (d+1) → ℝ) :
    (∑ i : Rows (d+1) (2*m), cosh (score q i)) ≤
      ((Fintype.card (Rows d (2*m)):ℝ) * (2*z m (q 0))) * exp (exponent m q) := by
  let Y := score (a:=2*m) (fun i : Fin d ↦ q i.succ)
  have hc : (0:ℝ) < Fintype.card (Rows d (2*m)) := by positivity
  have ht : (∑ i, exp (Y i)) / (Fintype.card (Rows d (2*m)):ℝ) ≤
      exp (((2*m:ℝ)^2-1) * (∑ i : Fin d, q i.succ ^ 2)/6) := by
    have h := product_subgaussian (2*m) (fun i : Fin d ↦ q i.succ)
    rw [Node.rms_sq,score_variance,Node.kappa] at h
    have hp := Node.boltz_pos Y
    refine (log_le_iff_le_exp hp).mp (h.trans_eq ?_)
    push_cast
    ring
  have hz : 0 ≤ 2*z m (q 0) := by
    rw [z_exp]
    exact mul_nonneg (by norm_num) (sum_nonneg fun i _ ↦ (exp_pos _).le)
  rw [factor,mul_assoc,exponent,exp_add]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (cosh_le_exp_half_sq _)
    ((div_le_iff₀ hc).mp ht) (sum_nonneg fun i _ ↦ (exp_pos _).le) (exp_pos _).le) hz).trans_eq ?_
  ring


theorem first_axis (m : ℕ) [NeZero m] (q : Fin (d+1) → ℝ) :
    let x := score (a:=2*m) q
    (∑ i, |cosh (x i) - cosh (m*q 0)|) ≤
      (∑ i, cosh (x i)) * (1 - exp (-(exponent m q))) := by
  intro x
  have h := mul_le_mul_of_nonneg_right (mass_bound m q) (exp_pos (-(exponent m q))).le
  rw [mul_assoc _ (exp _),← exp_add,add_neg_cancel,exp_zero,mul_one] at h
  rw [mul_sub,mul_one]
  exact (summed m q).trans (sub_le_sub_left h _)

/-- Reorder axes without changing the distribution of the projected scores. -/
theorem permute_sum (q : Fin d → ℝ) (σ : Equiv.Perm (Fin d)) (a : ℕ) (f : ℝ → ℝ) :
    ∑ i : Rows d a, f (score (q ∘ σ) i) = ∑ i : Rows d a, f (score q i) := by
  let e := Equiv.arrowCongr σ (Equiv.refl (Fin a))
  refine Fintype.sum_equiv e _ _ fun i ↦ congrArg f ?_
  rw [score,score,← Equiv.sum_comp σ (fun j ↦ q j * coord (e i j))]
  simp [e,Equiv.arrowCongr]

def coefficient (a d : ℕ) : ℝ :=
  1/8 + ((d:ℝ)-1)/(24*d) * (1-4/(a:ℝ)^2)

def upper (a d : ℕ) (u : ℝ) := 1 - exp (-(coefficient a d * u^2))

theorem coeff_pos (m d : ℕ) [NeZero m] : 0 < coefficient (2*m) (d+1) := by
  have hm : (1:ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  unfold coefficient
  push_cast
  have h : 0 ≤ 1-4/(2*m:ℝ)^2 := sub_nonneg.mpr
    ((div_le_one (by positivity : (0:ℝ)<(2*m:ℝ)^2)).mpr (by nlinarith))
  rw [add_sub_cancel_right]
  positivity

theorem major (m : ℕ) [NeZero m] (q : Fin (d+1) → ℝ)
    (h : ∀ i, q i ^ 2 ≤ q 0 ^ 2) :
    exponent m q ≤ coefficient (2*m) (d+1) * ((2*m:ℝ)^2 * ∑ i, q i ^ 2) := by
  have hm : (1:ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hs := sum_le_sum (s:=univ) fun i _ ↦ h i
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hs
  rw [← sub_nonneg]
  have he : coefficient (2*m) (d+1) * ((2*m:ℝ)^2 * ∑ i, q i ^ 2) - exponent m q =
      ((m:ℝ)^2-1)/(6*(d+1:ℝ)) * (((d:ℝ)+1)*q 0^2 - ∑ i, q i^2) := by
    unfold coefficient exponent
    rw [Fin.sum_univ_succ]
    push_cast
    field_simp
    ring
  rw [he]
  exact mul_nonneg (div_nonneg (by nlinarith) (by positivity)) (sub_nonneg.mpr hs)

theorem bound (m : ℕ) [NeZero m] (q : Fin (d+1) → ℝ) {u t : ℝ}
    (hq : (2*m:ℝ)^2 * (∑ i, q i^2) ≤ u^2)
    (hm : Median (score (a:=2*m) q) t) :
    risk (score (a:=2*m) q) t ≤ upper (2*m) (d+1) u := by
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun i ↦ q i ^ 2) univ_nonempty
  let σ := Equiv.swap (0:Fin (d+1)) j
  let p := q ∘ σ
  have h : ∀ i, p i^2 ≤ p 0^2 := fun i ↦ by
    simpa only [p,Function.comp_apply,σ,Equiv.swap_apply_left] using hj (σ i) (mem_univ _)
  have hn : (∑ i, p i^2) = ∑ i, q i^2 := Equiv.sum_comp σ (fun i ↦ q i^2)
  have he := major m p h
  rw [hn] at he
  have hu := he.trans (mul_le_mul_of_nonneg_left hq (coeff_pos m d).le)
  have hp : (0:ℝ) < ∑ i : Rows (d+1) (2*m), cosh (score q i) :=
    sum_pos (fun _ _ ↦ cosh_pos _) univ_nonempty
  rw [risk,div_le_iff₀ hp,mul_comm (upper _ _ _)]
  refine (median_le _ hm (cosh (m*p 0))).trans ?_
  rw [← permute_sum q σ (2*m) (fun z ↦ |cosh z - cosh (m*p 0)|),
    ← permute_sum q σ (2*m) cosh]
  exact (first_axis m p).trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (exp_le_exp.mpr (neg_le_neg hu)) _) (sum_nonneg fun i _ ↦ (cosh_pos _).le))


theorem gain (a d : ℕ) [NeZero d] :
    (1-1/(a:ℝ)^2)/6 - coefficient a d = (1-4/(a:ℝ)^2)/(24*d) := by
  have hd : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  unfold coefficient
  simp only [div_eq_mul_inv]
  field_simp
  ring

open ProductGrid Oracle
variable {m o : ℕ} [NeZero m] [NeZero o] {R M β : ℝ}

theorem leaf_bound (q : Fin (d+1) → ℝ) {t : ℝ}
    (hq : R^2 * (∑ i, q i^2) ≤ β^2)
    (ht : Median (score (a:=2*m) (weights R q o (2*m))) t) :
    risk (score (a:=2*m) (weights R q o (2*m))) t ≤ upper (2*m) (d+1) (β/o) := by
  apply bound m _ _ ht
  have ho : 0 < (o:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne o)
  have hm : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  simp only [weights,mul_pow, ← mul_sum,Nat.cast_mul,Nat.cast_ofNat,div_pow]
  field_simp
  exact hq

/-- Access to the fixed leaf summaries suffices for this uniform error. -/
theorem certified {E Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hM : 0 ≤ M) (e : E) (he : ‖e‖ = 1)
    (node : Q → Finset (Rows (d+1) (o*(2*m))))
    (hn : ∀ j, Coarse (layer (d+1) o (2*m)) (node j))
    (id : Rows (d+1) o → Q) (hid : ∀ c, node (id c) = leaf (2*m) c) :
    M * upper (2*m) (d+1) (β/o) ∈ errors (o:=o) (a:=2*m) E R M β node := by
  rw [NodeRisk.zero_read_iff hM e he node hn id hid]
  intro q hq t ht
  exact mul_le_mul_of_nonneg_left (leaf_bound q hq.le ht) hM

/-- These two rational tests settle every point in Figure 7(b).
The four median cases lie at u = 1/4, and the next grid step is 1/2. -/
theorem planar_quarter (a : ℕ) {u : ℝ} (hu : 0 ≤ u) (hs : u ≤ 1/4) :
    upper a 2 u < 1/100 := by
  have hc : coefficient a 2 ≤ 7/48 := by
    unfold coefficient
    norm_num
    linarith [show 0 ≤ 4/(a:ℝ)^2 by positivity]
  calc
    upper a 2 u ≤ coefficient a 2 * u^2 := by
      unfold upper
      linarith [add_one_le_exp (-(coefficient a 2 * u^2))]
    _ ≤ (7/48:ℝ) * (1/4)^2 :=
      mul_le_mul hc (pow_le_pow_left₀ hu hs 2) (sq_nonneg u) (by norm_num)
    _ < _ := by norm_num

theorem above_half {u : ℝ} (hu : 1/2 ≤ u) : 1/100 < Quartet.lower u := by
  let x := u/(2*√2)
  have hx : 1/9 < x := by
    unfold x
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have he : 11/9 < exp x * exp x := by
    rw [← exp_add]
    linarith [add_one_le_exp (x+x)]
  have ht : 1/10 < tanh x := by
    rw [tanh_eq,lt_div_iff₀ (by positivity),exp_neg]
    field_simp
    nlinarith
  unfold Quartet.lower
  change 1/100 < tanh x ^ 2
  nlinarith

end CertifiedAttention.Slice
