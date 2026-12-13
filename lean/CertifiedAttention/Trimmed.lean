module

public import CertifiedAttention.Mixed

/-!
# Choosing individual rows for known keys

At any fixed row budget there is an optimal affine fit whose zero
residuals determine the whole prediction. This covers ties and rank
deficiency. The purchased rows can be taken to have the largest
absolute residuals for this fit.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Mixed
open Real Finset Recovery

variable {T D : Type*} [Fintype T] [DecidableEq T] [Fintype D]
    (F : D → T → ℝ) (p : T → ℝ)

theorem midpoint (x y : ℝ) (h : |y| ≤ |x|) :
    |x-y|+|x+y| = 2*|x| := by
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx] at h ⊢
    obtain ⟨h₁,h₂⟩ := abs_le.mp h
    rw [abs_of_nonneg (by linarith : 0 ≤ x-y),abs_of_nonneg (by linarith : 0 ≤ x+y)]
    ring
  · rw [abs_of_nonpos hx] at h ⊢
    obtain ⟨h₁,h₂⟩ := abs_le.mp h
    rw [abs_of_nonpos (by linarith : x-y ≤ 0),abs_of_nonpos (by linarith : x+y ≤ 0)]
    ring

def zeros (a : D → ℝ) := univ.filter fun i ↦ p i = fit F a i

/-- The fitted rows span the full row space, expressed by the kernel test. -/
def determining (a : D → ℝ) :=
  ∀ v : D → ℝ, (∀ i ∈ zeros F p a, fit F v i = 0) → ∀ i, fit F v i = 0

theorem improve (U : Finset T) (a : D → ℝ)
    (ha : ∀ b, trimmed F p U a ≤ trimmed F p U b)
    (hn : ¬ determining F p a) :
    ∃ b, trimmed F p U b = trimmed F p U a ∧ zeros F p a ⊂ zeros F p b := by
  unfold determining at hn
  push Not at hn
  obtain ⟨v,hv,j,hj⟩ := hn
  let S := univ.filter fun i ↦ fit F v i ≠ 0
  obtain ⟨k,hk,hmin⟩ := exists_min_image S (fun i ↦ |(p i-fit F a i) / fit F v i|)
    ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have hk' : fit F v k ≠ 0 := (mem_filter.mp hk).2
  let t := (p k - fit F a k) / fit F v k
  let g (z : ℝ) := a + z • v
  have move (z : ℝ) (i : T) : fit F (g z) i = fit F a i + z * fit F v i := by
    simp [fit,g,add_mul,sum_add_distrib,mul_sum,mul_assoc]
  have h (i : T) : |t*fit F v i| ≤ |p i-fit F a i| := by
    by_cases hi : fit F v i = 0
    · simp [hi]
    have hm := hmin i (mem_filter.mpr ⟨mem_univ _,hi⟩)
    rw [abs_div (p i - fit F a i)] at hm
    rw [abs_mul]
    exact (le_div_iff₀ (abs_pos.mpr hi)).mp hm
  have hsum : trimmed F p U (g t) + trimmed F p U (g (-t)) = 2*trimmed F p U a := by
    rw [trimmed,trimmed,trimmed,← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [move,move,neg_mul,← sub_sub,← sub_sub,sub_neg_eq_add]
    exact midpoint _ _ (h i)
  refine ⟨g t,by linarith [ha (g t),ha (g (-t))],?_,?_⟩
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,by rw [move,hv i hi,mul_zero,add_zero]; exact
      (mem_filter.mp hi).2⟩
  · intro hsub
    have hstep : t * fit F v k = p k - fit F a k := div_mul_cancel₀ _ hk'
    exact hk' (hv k (hsub (mem_filter.mpr ⟨mem_univ _,by rw [move,hstep,add_sub_cancel]⟩)))

theorem interpolate (U : Finset T) :
    ∃ a, determining F p a ∧ ∀ b, trimmed F p U a ≤ trimmed F p U b := by
  classical
  let P (a : D → ℝ) := ∀ b, trimmed F p U a ≤ trimmed F p U b
  let S := univ.filter fun I : Finset T ↦ ∃ a, P a ∧ zeros F p a = I
  have hS : S.Nonempty := by
    obtain ⟨_,_,⟨⟨a,ha⟩,h⟩⟩ := optimal F p U (fun (_ : T → ℝ) ↦ ()) zero_le_one (1:ℝ)
      (by simp) (fun _ ↦ rfl)
    refine ⟨zeros F p a,mem_filter.mpr ⟨mem_univ _,a,?_,rfl⟩⟩
    exact fun b ↦ ha.le.trans (h ⟨b,rfl⟩)
  obtain ⟨I,hI,hm⟩ := exists_max_image S card hS
  obtain ⟨a,ha,rfl⟩ := (mem_filter.mp hI).2
  refine ⟨a,?_,ha⟩
  by_contra hn
  obtain ⟨b,hb,h'⟩ := improve F p U a ha hn
  have hP : P b := fun c ↦ hb.le.trans (ha c)
  exact (not_lt_of_ge (hm _ (mem_filter.mpr ⟨mem_univ _,b,hP,rfl⟩))) (card_lt_card h')

/-- A determining fit can be recovered by interpolating at most
the number of feature coordinates, even if this system is singular. -/
theorem small_basis (a : D → ℝ) (ha : determining F p a) :
    ∃ B : Finset T, B.card ≤ Fintype.card D ∧ B ⊆ zeros F p a ∧
      ∀ b, (∀ i ∈ B, p i = fit F b i) → fit F b = fit F a := by
  let row (i : ↥(zeros F p a)) (j : D) := F j i
  obtain ⟨κ,f,hf,hs,hi⟩ := exists_linearIndependent' ℝ row
  let _ := Fintype.ofInjective f hf
  let B := univ.image (fun j ↦ (f j).val)
  refine ⟨B,card_image_le.trans ?_,?_,?_⟩
  · simpa only [card_univ,Module.finrank_fintype_fun_eq_card] using hi.fintype_card_le_finrank
  · intro i h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact (f j).property
  intro b hb
  let L : (D → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ ∑ j, (b-a) j * w j
      map_add' := by intros; simp [mul_add,sum_add_distrib]
      map_smul' := by intros; simp [mul_left_comm,Finset.mul_sum] }
  have diff (i : T) : fit F (b-a) i = fit F b i - fit F a i := by
    simp [fit,sub_mul,sum_sub_distrib]
  have hk : Submodule.span ℝ (Set.range row) ≤ LinearMap.ker L := by
    rw [← hs]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j,rfl⟩
    change fit F (b-a) (f j).val = 0
    rw [diff,← hb _ (mem_image.mpr ⟨j,mem_univ _,rfl⟩),
      (mem_filter.mp (f j).property).2,sub_self]
  have he := ha (b-a) (fun i h ↦ hk (Submodule.subset_span
    (Set.mem_range_self (f:=row) (⟨i,h⟩ : ↥(zeros F p a)))))
  exact funext fun i ↦ sub_eq_zero.mp ((diff i).symm.trans (he i))

/-- The best fixed purchase of k rows for any fixed feature array. -/
theorem select_rows (k : ℕ) (hk : k ≤ Fintype.card T) :
    ∃ U : Finset T, U.card = k ∧ ∃ a, determining F p a ∧
      (∀ V : Finset T, V.card = k → ∀ b, trimmed F p U a ≤ trimmed F p V b) ∧
      ∀ i ∈ U, ∀ j ∉ U, |p j - fit F a j| ≤ |p i - fit F a i| := by
  choose c hdet hmin using interpolate F p
  obtain ⟨U,hU,hopt⟩ := exists_min_image (powersetCard k (univ : Finset T))
    (fun V ↦ trimmed F p V (c V)) (powersetCard_nonempty.mpr (by simpa using hk))
  have hc : U.card = k := (mem_powersetCard.mp hU).2
  have best (V : Finset T) (hV : V.card = k) (b : D → ℝ) :
      trimmed F p U (c U) ≤ trimmed F p V b :=
    (hopt V (mem_powersetCard.mpr ⟨subset_univ _,hV⟩)).trans (hmin V b)
  refine ⟨U,hc,c U,hdet U,best,?_⟩
  intro i hi j hj
  have hj' : j ∉ U.erase i := fun h ↦ hj (mem_of_mem_erase h)
  have he : (insert j (U.erase i)).card = k := by
    rw [card_insert_of_notMem hj',card_erase_of_mem hi]
    have := card_pos.mpr ⟨i,hi⟩
    omega
  let w (l : T) := |p l - fit F (c U) l|
  have h := best _ he (c U)
  have h₁ := sum_sdiff (f:=w) (subset_univ U)
  have h₂ := sum_sdiff (f:=w) (subset_univ (insert j (U.erase i)))
  rw [sum_insert hj',sum_erase_eq_sub hi] at h₂
  change (∑ l ∈ univ \ U, w l) ≤ ∑ l ∈ univ \ insert j (U.erase i), w l at h
  change w j ≤ w i
  linarith

/-- A single cell with keys -1,0,1,1. One light row eliminates all
risk. Reading a heaviest row instead leaves the second difference. -/
def line : Fin 2 → Fin 4 → ℝ := ![![1,1,1,1],![-1,0,1,1]]

theorem erase_row (p : Fin 4 → ℝ) (j : Fin 4) (a : Fin 2 → ℝ) :
    trimmed line p {j} a = ∑ i, if i=j then 0 else |p i - fit line a i| := by
  have ht : univ \ {j} = univ.filter (fun i ↦ i ≠ j) := by ext i; simp
  rw [trimmed,ht,sum_filter]
  simp

theorem four (u v w : ℝ) (h : v ≤ (u+w)/2) :
    let p : Fin 4 → ℝ := ![u,v,w,w]
    IsLeast (Set.range (trimmed line p {0})) 0 ∧
    IsLeast (Set.range (trimmed line p {2})) ((u+w)/2-v) := by
  intro p
  constructor
  · refine ⟨⟨![v,w-v],?_⟩,?_⟩
    · rw [erase_row,Fin.sum_univ_four]
      norm_num [fit,line,Fin.sum_univ_two,p]
    · rintro _ ⟨b,rfl⟩
      exact sum_nonneg fun _ _ ↦ abs_nonneg _
  · refine ⟨⟨![(u+w)/2,(w-u)/2],?_⟩,?_⟩
    · rw [erase_row,Fin.sum_univ_four]
      norm_num [fit,line,Fin.sum_univ_two,p]
      rw [show u - ((u+w)/2 + -((w-u)/2)) = 0 by ring,
          show w - ((u+w)/2 + (w-u)/2) = 0 by ring,
          abs_of_nonpos (sub_nonpos.mpr h), abs_zero]
      ring
    · rintro _ ⟨b,rfl⟩
      rw [erase_row,Fin.sum_univ_four]
      norm_num [fit,line,Fin.sum_univ_two,p]
      linarith [le_abs_self (u - (b 0 + -b 1)),le_abs_self (w - (b 0 + b 1)),
        neg_le_abs (v - b 0), abs_nonneg (u - (b 0 + -b 1)),abs_nonneg (w - (b 0 + b 1))]

theorem attention_gap (Z : ℝ) (hz : 0 < Z) :
    let p : Fin 4 → ℝ := ![exp (-1)/Z,1/Z,exp 1/Z,exp 1/Z]
    IsLeast (Set.range (trimmed line p {0})) 0 ∧
    IsLeast (Set.range (trimmed line p {2})) ((cosh 1-1)/Z) ∧
    0 < (cosh 1-1)/Z := by
  have hp : 1 < cosh 1 := by
    rw [← cosh_zero,cosh_lt_cosh]
    norm_num
  have hd : 0 < (cosh 1-1)/Z := div_pos (sub_pos.mpr hp) hz
  have he : (exp (-1)/Z+exp 1/Z)/2 - 1/Z = (cosh 1-1)/Z := by
    rw [cosh_eq]; ring
  obtain ⟨lo,hi⟩ := four (exp (-1)/Z) (1/Z) (exp 1/Z) (by linarith)
  exact ⟨lo,he ▸ hi,hd⟩

end CertifiedAttention.Mixed
