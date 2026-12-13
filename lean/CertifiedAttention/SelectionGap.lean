module

public import CertifiedAttention.SelectionData

/-!
# Positive one-in-three satisfiability as an attention purchase

The proof gives both reductions on witnesses. A satisfying assignment
chooses t rows for exact recovery. Any set of at most t rows with risk
below the gap determines a satisfying assignment by its indices alone.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Gap
open Finset Real Recovery Mixed CertifiedAttention.Symmetric

variable {t m : ℕ} (P : Formula t m) {v : Fin t → Bool} {U : Finset (Row t m)}

def chosen (m : ℕ) (v : Fin t → Bool) : Finset (Row t m) :=
  univ.image fun i ↦ literal i (!v i)

theorem size (m : ℕ) (v : Fin t → Bool) : (chosen m v).card = t := by
  rw [chosen,card_image_of_injective,card_univ,Fintype.card_fin]
  intro i j h
  exact (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1

def assignment (U : Finset (Row t m)) (i : Fin t) := decide (literal i false ∈ U)

theorem covered (hu : U.card ≤ t) (h : ∀ i, literal i false ∈ U ∨ literal i true ∈ U) :
    chosen m (assignment U) = U := by
  refine eq_of_subset_of_card_le ?_ (hu.trans_eq (size m _).symm)
  intro r hr
  obtain ⟨i,_,rfl⟩ := mem_image.mp hr
  by_cases hi : literal i false ∈ U
  · simp [assignment,hi]
  · simpa [assignment,hi] using (h i).resolve_left hi

theorem kept (m : ℕ) (v : Fin t → Bool) (i : Fin t) :
    literal i (v i) ∉ chosen m v := by
  simp [literal,chosen]

theorem survives (hu : U.card ≤ t) (b : Bool) :
    ∃ l : Fin (t+1), anchor b l ∉ U := by
  by_contra! hn
  let f : Fin (t+1) → Row t m := anchor b
  have hf : Function.Injective f := by
    intro i j h
    exact (Prod.mk.inj (Sum.inl.inj h)).2
  have hi : univ.image f ⊆ U := by
    intro i hi
    obtain ⟨k,_,rfl⟩ := mem_image.mp hi
    exact hn k
  have ha := (card_le_card hi).trans hu
  rw [card_image_of_injective _ hf,card_univ,Fintype.card_fin] at ha
  omega

def val (b : Bool) : ℝ := if b then 2 else 1
def solution (v : Fin t → Bool) : Coeff t
  | some (some i) => val (v i)
  | _ => 0

theorem triple {x y z : Bool} (h : one x y z) : val x + val y + val z = 4 := by
  cases x <;> cases y <;> cases z <;> norm_num [one,val] at *

theorem zero (h : sat P v) : trimmed (features (key P)) target (chosen m v) (solution v) = 0 := by
  refine sum_eq_zero fun i hi ↦ ?_
  rw [abs_eq_zero,sub_eq_zero]
  change target i = pred P (solution v) i
  rcases i with ⟨b,l⟩ | ⟨j,b⟩ | j
  · rw [show pred P (solution v) (.inl (b,l)) = _ from anchor_pred P _ b l]
    simp [target,solution]
  · have he : b = v j := by
      have hu : literal j b ∉ chosen m v := (mem_sdiff.mp hi).2
      have hn : b ≠ !v j := fun hb ↦ hu (mem_image.mpr ⟨j,mem_univ _,by rw [hb]⟩)
      cases hv : v j <;> cases b <;> simp_all
    rw [show pred P (solution v) (.inr (.inl (j,b))) = _ from literal_pred P _ j b,he]
    cases hv : v j <;> norm_num [target,solution,hv,val]
  · rw [show pred P (solution v) (.inr (.inr j)) = _ from constraint_pred P _ j]
    simp only [target,solution,triple (h j)]
    norm_num

def lossAt (U : Finset (Row t m)) (a : Coeff t) :=
  trimmed (features (key P)) target U a

theorem each (a : Coeff t) (i : Row t m) (hi : i ∉ U) :
    |target i - pred P a i| ≤ lossAt P U a :=
  single_le_sum (f:=fun j ↦ |target j - pred P a j|) (fun _ _ ↦ abs_nonneg _)
    (mem_sdiff.mpr ⟨mem_univ _,hi⟩)

def c (a : Coeff t) := 1 - a none + a (some none)

theorem level (a : Coeff t) (hu : U.card ≤ t) (hl : lossAt P U a < 1/13) :
    10 * lossAt P U a < c a := by
  obtain ⟨l,hl'⟩ := survives hu false
  obtain ⟨i,hi⟩ := survives hu true
  have h0 := each P a _ hl'
  have h1 := each P a _ hi
  rw [anchor_pred] at h0 h1
  simp [anchor,target] at h0 h1
  unfold c
  linarith [(abs_le.mp h0).2,(abs_le.mp h1).2]

theorem rows (a : Coeff t) (hu : U.card ≤ t) (hl : lossAt P U a < 1/13) :
    chosen m (assignment U) = U := by
  refine covered hu fun i ↦ ?_
  by_contra! hh
  have h0 := each P a _ hh.1
  have h1 := each P a _ hh.2
  have hc := level P a hu hl
  rw [literal_pred P] at h0 h1
  simp only [target,literal,Bool.false_eq_true,ite_false,ite_true,one_mul] at h0 h1
  unfold c at hc
  linarith [(abs_le.mp h0).1,(abs_le.mp h0).2,(abs_le.mp h1).1,(abs_le.mp h1).2]

theorem near (a : Coeff t) (hu : U.card ≤ t) (hl : lossAt P U a < 1/13) (i : Fin t) :
    |a (some (some i)) - val (assignment U i) * c a| ≤ 2 * lossAt P U a := by
  have hi : literal i (assignment U i) ∉ U :=
    fun h ↦ kept m (assignment U) i ((rows P a hu hl).symm ▸ h)
  have h := each P a _ hi
  rw [literal_pred P] at h
  have hp := (abs_nonneg _).trans h
  cases he : assignment U i <;>
    simp only [he,literal,target,val,c,Bool.false_eq_true,ite_true,ite_false,one_mul] at h ⊢ <;>
    rw [abs_le] <;> constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2]

theorem force {x y z : Bool} {u v w k T : ℝ}
    (hc : 10*T < k) (hu : |u - val x*k| ≤ 2*T) (hv : |v-val y*k| ≤ 2*T)
    (hw : |w-val z*k| ≤ 2*T) (hs : |k-(u+v+w)/4| ≤ T) : one x y z := by
  obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
  obtain ⟨hv₁,hv₂⟩ := abs_le.mp hv
  obtain ⟨hw₁,hw₂⟩ := abs_le.mp hw
  obtain ⟨hs₁,hs₂⟩ := abs_le.mp hs
  have hsum : |(val x+val y+val z)*k-4*k| ≤ 10*T := by
    rw [abs_le]; constructor <;> linarith
  cases x <;> cases y <;> cases z <;> norm_num [one,val] at hsum ⊢ <;>
    linarith [(abs_le.mp hsum).1,(abs_le.mp hsum).2]

theorem decide_sat (a : Coeff t) (hu : U.card ≤ t) (hl : lossAt P U a < 1/13) :
    sat P (assignment U) := by
  intro j
  have hi : constraint j ∉ U := by
    rw [← rows P a hu hl]
    simp [constraint,chosen,literal]
  have hj := each P a _ hi
  rw [constraint_pred] at hj
  refine force (level P a hu hl) (near P a hu hl _) (near P a hu hl _)
    (near P a hu hl _) ?_
  simp only [c,constraint,target] at hj ⊢
  convert hj using 2
  ring

def gap (t m : ℕ) := 1 / (40 * (n t m : ℝ))

theorem comparison (t m : ℕ) : gap t m < delta / Z t m * (1/13) := by
  obtain ⟨hp,hz⟩ := Z_bounds t m
  have hn : 0 < (n t m : ℝ) := by linarith
  have hd := mul_lt_mul_of_pos_right delta_gt hn
  unfold gap
  field_simp
  linarith

theorem complete (hv : sat P v) :
    ∃ a, trimmed (features (key P)) (prob z) (chosen m v) a = 0 := by
  exact ⟨convert m (solution v),by rw [risk_scale,zero P hv,mul_zero]⟩

theorem extract (hu : U.card ≤ t) (a : Coeff t)
    (ha : trimmed (features (key P)) (prob z) U a < gap t m) :
    sat P (assignment U) := by
  obtain ⟨w,rfl⟩ := onto m a
  have hd := div_pos (zero_lt_one.trans delta_gt) (Z_bounds t m).1
  rw [risk_scale] at ha
  exact decide_sat P w hu (lt_of_mul_lt_mul_left (ha.trans (comparison t m)) hd.le)

/-- At price t+2 and budget 2t+2 there is room for at most one
summary. S is its support or the empty set if no summary is bought. -/
def allowed (S U : Finset (Row t m)) :=
  (S = univ ∨ 2*S.card ≤ n t m+1) ∧
  (if S = ∅ then 0 else t+2) + U.card ≤ 2*t+2

def block (S : Finset (Row t m)) (j : Option (Option (Fin t))) (i : Row t m) :=
  if i ∈ S then features (key P) j i else 0

theorem missed {S : Finset (Row t m)} (ht : 0 < t) (h : allowed S U) (hs : S ≠ univ) :
    ∃ i, i ∉ S ∧ i ∉ U := by
  have hsize : n t m = 4*t+2+m := count t m
  have h1 := h.1.resolve_left hs
  have h2 := h.2
  have hlt : S.card + U.card < (univ : Finset (Row t m)).card := by
    rw [card_univ,count]
    by_cases he : S = ∅
    · rw [he,card_empty]
      rw [ite_eq_left he] at h2
      omega
    · rw [ite_eq_right he] at h2
      omega
  have hneq := (card_union_le S U).trans_lt hlt
  obtain ⟨i,_,hi⟩ := exists_of_ssubset (show S ∪ U ⊂ univ from
    ⟨subset_univ _,fun h' ↦ not_le.mpr hneq (card_le_card h')⟩)
  exact ⟨i,fun hi' ↦ hi (mem_union_left _ hi'),fun hi' ↦ hi (mem_union_right _ hi')⟩

theorem single_mass (i : Row t m) : gap t m < prob z i := by
  obtain ⟨hp,hz⟩ := Z_bounds t m
  have hn : 0 < (n t m : ℝ) := by linarith
  change 1/(40*(n t m : ℝ)) < exp (z i)/ Z t m
  rw [div_lt_div_iff₀ (by positivity) hp]
  linarith [mul_lt_mul_of_pos_right (weights i).1 hn]

/-- A good fixed purchase must contain the root and must determine
a satisfying assignment, even with arbitrary sign-invariant side data. -/
theorem any_purchase {S : Finset (Row t m)} {B : Type}
    (ht : 0 < t) (h : allowed S U) (side : (Row t m → ℝ) → B)
    (even : ∀ v, side (-v) = side v) {x : ℝ}
    (hr : x ∈ risks (addRows (block P S) U) (prob z) side 1)
    (hx : x < gap t m) : S = univ ∧ sat P (assignment U) := by
  obtain ⟨c,hc,⟨⟨a,ha⟩,_⟩⟩ := optimal (block P S) (prob z) U side zero_le_one
    (1:ℝ) (by simp) even
  have hm := hc.2 hr
  rw [one_mul,← ha] at hm
  have hroot : S = univ := by
    by_contra hs
    obtain ⟨i,hi,hj⟩ := missed ht h hs
    have hf : fit (block P S) a i = 0 := by simp [fit,block,hi]
    have hit : |prob z i - fit (block P S) a i| ≤ trimmed (block P S) (prob z) U a :=
      single_le_sum (f:=fun j ↦ |prob z j - fit (block P S) a j|) (fun _ _ ↦ abs_nonneg _)
        (mem_sdiff.mpr ⟨mem_univ _,hj⟩)
    rw [hf,sub_zero] at hit
    exact (single_mass i).not_ge (((le_abs_self _).trans hit).trans (hm.trans hx.le))
  subst S
  have h0 := h.2
  rw [ite_eq_right (univ_nonempty.ne_empty)] at h0
  have hF : block P univ = features (key P) := by funext j i; simp [block]
  rw [hF] at hm
  exact ⟨rfl,extract P (by omega) a (hm.trans_lt hx)⟩

theorem affordable (m : ℕ) (v : Fin t → Bool) :
    allowed univ (chosen m v) := by
  refine ⟨Or.inl rfl,?_⟩
  rw [ite_eq_right (univ_nonempty.ne_empty),size]
  omega

theorem exact_root (hv : sat P v) {B : Type} (side : (Row t m → ℝ) → B) :
    0 ∈ risks (addRows (block P univ) (chosen m v)) (prob z) side 1 := by
  obtain ⟨a,ha⟩ := complete P hv
  obtain ⟨b,hb⟩ := right (features (key P)) (prob z) (chosen m v) a
  have hx := risk_upper (addRows (features (key P)) (chosen m v)) (prob z) side (M:=1) b
  have hF : block P univ = features (key P) := by funext j i; simp [block]
  rw [hF]
  rwa [hb,ha,mul_zero] at hx

/-- Equivalence for actual softmax scores, all affordable supports
and arbitrary deterministic decoders of a fixed purchase. -/
theorem reduction (ht : 0 < t) {B : Type} (side : (Row t m → ℝ) → B)
    (even : ∀ v, side (-v) = side v) :
    (∃ v, sat P v) ↔ ∃ S U, allowed S U ∧ ∃ x < gap t m,
      x ∈ risks (addRows (block P S) U) (prob (score (key P) query)) side 1 := by
  rw [scores]
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨univ,chosen m v,affordable _ _,0,by unfold gap n; positivity,exact_root P hv side⟩
  · rintro ⟨S,U,h,x,hx,hr⟩
    exact ⟨_,(any_purchase P ht h side even hr hx).2⟩

end CertifiedAttention.Gap
