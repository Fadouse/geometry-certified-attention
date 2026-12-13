module

public import CertifiedAttention.Resolution
public import CertifiedAttention.Readout

/-!
# A certified level or a full scan (Theorem 6, upper bound)

A layer enumerates the same finite row type in disjoint cells, possibly of
unequal cardinality. Only the cardinality and diameter conditions on layers
enter the upper bound. The decoder uses the first affordable depth.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Tree
open Finset Real Block Attention Level Resolution

structure Layer (T : Type*) where
  I : Type
  J : I → Type
  cells : Fintype I
  rows : ∀ i, Fintype (J i)
  inhabited : Nonempty I
  positive : ∀ i, Nonempty (J i)
  enum : Sigma J ≃ T

attribute [instance] Layer.cells Layer.rows Layer.inhabited Layer.positive

variable {T K E : Type*} [Fintype T] [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

def softmax (s : T → ℝ) (v : T → E) :=
  (∑ j, exp (s j))⁻¹ • ∑ j, exp (s j) • v j

def group {A : Type*} (P : Layer T) (f : T → A) (i : P.I) (j : P.J i) := f (P.enum ⟨i,j⟩)

theorem regroup (P : Layer T) (s : T → ℝ) (v : T → E) :
    softmax s v = dense (group P s) (group P v) := by
  rw [softmax, ← P.enum.sum_comp (fun j ↦ exp (s j)),
    ← P.enum.sum_comp (fun j ↦ exp (s j) • v j), Fintype.sum_sigma, Fintype.sum_sigma]
  rfl

def diameter (H : ℝ) (d ℓ : ℕ) := H * (2:ℝ)^(-((ℓ:ℝ)/d))

theorem sweep {d : ℕ} (hd : 0 < d) (H : ℝ) (t : ℕ) :
    diameter H d (d*t) = H * scale t := by
  have hd' : (d:ℝ) ≠ 0 := by positivity
  rw [diameter, Nat.cast_mul, mul_div_cancel_left₀ _ hd', Real.rpow_neg (by norm_num),
      Real.rpow_natCast, scale]

structure Regular (k : T → K) (P : ℕ → Layer T) (d b J : ℕ) (H : ℝ) : Prop where
  dim : 0 < d
  size : Fintype.card T ≤ b*2^J
  count : ∀ ℓ, ℓ ≤ J → Fintype.card (P ℓ).I ≤ 2^ℓ
  mesh : ∀ ℓ, ℓ ≤ J → ∀ i j l,
    ‖group (P ℓ) k i j - group (P ℓ) k i l‖ ≤ diameter H d ℓ

structure Result (E : Type*) where
  output : E
  error : ℝ
  probes : ℕ

def correct (x : E) (ε W : ℝ) (y : Result E) : Prop :=
  ‖x - y.output‖ ≤ y.error ∧ y.error ≤ ε ∧ (y.probes:ℝ) ≤ W

def cheap (n J : ℕ) (cost : ℕ → ℝ) (ε : ℝ) (ℓ : ℕ) :=
  ℓ ≤ J ∧ 2^ℓ < n ∧ cost ℓ ≤ ε

open Classical in
def select (x : E) (n J : ℕ) (cost : ℕ → ℝ) (ε : ℝ) (out : ℕ → Result E) :=
  if h : ∃ ℓ, cheap n J cost ε ℓ then out (Nat.find h) else ⟨x,0,n⟩

omit [NormedSpace ℝ E] in
theorem select_correct (x : E) (n J : ℕ) (cost : ℕ → ℝ) {ε W : ℝ} (he : 0 < ε)
    (out : ℕ → Result E) (ho : ∀ ℓ, ℓ ≤ J →
      correct x (cost ℓ) (2^ℓ) (out ℓ))
    (hw : (n:ℝ) ≤ W ∨ ∃ ℓ, ℓ ≤ J ∧ cost ℓ ≤ ε ∧ (2:ℝ)^ℓ ≤ W) :
    correct x ε W (select x n J cost ε out) := by
  classical
  unfold select
  split
  next h =>
    obtain ⟨hJ,hn,hc⟩ := Nat.find_spec h
    obtain ⟨hx,hy,hp⟩ := ho _ hJ
    refine ⟨hx, hy.trans hc, hp.trans ?_⟩
    have hs : (2:ℝ)^(Nat.find h) < n := by exact_mod_cast hn
    rcases hw with hW | ⟨ℓ,hℓ,hε,hW⟩
    · exact hs.le.trans hW
    by_cases h' : 2^ℓ < n
    · exact (pow_le_pow_right₀ (by norm_num) (Nat.find_min' h ⟨hℓ,h',hε⟩)).trans hW
    · exact hs.le.trans (le_trans (by exact_mod_cast le_of_not_gt h') hW)
  next h =>
    refine ⟨by simp, he.le, ?_⟩
    rcases hw with hW | ⟨ℓ,hℓ,hε,hW⟩
    · exact hW
    · have hn : n ≤ 2^ℓ := le_of_not_gt fun h' ↦ h ⟨ℓ,hℓ,h',hε⟩
      exact le_trans (by exact_mod_cast hn) hW

variable (k : T → K) (P : ℕ → Layer T) (q : K →L[ℝ] ℝ) (v : T → E)
  (r d J : ℕ) (H M : ℝ) (R : ℝ → ℝ)

def report (ℓ : ℕ) : Result E :=
  let s := group (P ℓ) (q ∘ k)
  let h := diameter H d ℓ
  ⟨prediction s (group (P ℓ) v) r (‖q‖*h),
    price s r M (R h) (‖q‖*h), Fintype.card (P ℓ).I⟩

def algorithm (ε : ℝ) : Result E :=
  select (softmax (q ∘ k) v) (Fintype.card T) J
    (fun ℓ ↦ let h := diameter H d ℓ; budget r M (R h) (‖q‖*h))
    ε (report k P q v r d H M R)

theorem upper {b p : ℕ} {C ε : ℝ} (hg : Regular k P d b J H)
    (he : 0 < ε) (he' : ε ≤ 1) (hp : p ≠ 0) (hv : ∀ j, ‖v j‖ ≤ M)
    (hr : ∀ ℓ, ℓ ≤ J → ∀ i j, ‖group (P ℓ) v i j - mean (group (P ℓ) v i)‖ ≤
      R (diameter H d ℓ))
    (hrate : ∀ t, budget r M (R (H*scale t)) (‖q‖*(H*scale t)) ≤ C * scale t ^ p) :
    correct (softmax (q ∘ k) v) ε
      (upperConst d p b C * target d p (Fintype.card T) ε) (algorithm k P q v r d J H M R ε) := by
  apply select_correct _ _ _ _ he
  · intro ℓ hℓ
    rw [regroup (P ℓ)]
    have hs := certified (group (P ℓ) (q ∘ k)) (group (P ℓ) v) r
      (fun i j ↦ hv _) (hr ℓ hℓ) (fun i ↦ score_radius q _ (hg.mesh ℓ hℓ i))
    exact ⟨hs.1, hs.2, by simp only [report]; exact_mod_cast hg.count ℓ hℓ⟩
  · rcases Resolution.choose d p _ b J hp (C := C) he he' hg.size with hn | ⟨t, ht,hc,hw⟩
    · exact Or.inl hn
    · exact Or.inr ⟨d*t,ht,by rw [sweep hg.dim]; exact (hrate t).trans hc, hw⟩

theorem bounded_upper {b : ℕ} {ε : ℝ} (hg : Regular k P d b J H)
    (he : 0 < ε) (he' : ε ≤ 1) (hH : 0 ≤ H) (hM : 0 ≤ M) (hv : ∀ j, ‖v j‖ ≤ M) :
    correct (softmax (q ∘ k) v) ε
      (upperConst d (r+1) b (budget r M (2*M) (‖q‖*H)) *
        target d (r+1) (Fintype.card T) ε) (algorithm k P q v r d J H M (fun _ ↦ 2*M) ε) := by
  apply upper _ _ _ _ _ _ _ _ _ _ hg he he' (by omega) hv
  · intro ℓ _ i j
    have hv' : ∀ j, ‖group (P ℓ) v i j‖ ≤ M := fun _ ↦ hv _
    exact (norm_sub_le _ _).trans ((add_le_add (hv' j) (mean_le _ hv')).trans_eq (by ring))
  · intro t
    rw [← mul_assoc ‖q‖]
    exact bounded_rate r t hM (by positivity)

theorem lipschitz_upper {b : ℕ} {ε L : ℝ} (hg : Regular k P d b J H)
    (he : 0 < ε) (he' : ε ≤ 1) (hH : 0 ≤ H) (hM : 0 ≤ M) (hv : ∀ j, ‖v j‖ ≤ M)
    (hL : 0 ≤ L) (hlip : ∀ i j, ‖v i - v j‖ ≤ L * ‖k i - k j‖) :
    correct (softmax (q ∘ k) v) ε
      (upperConst d (r+2) b (budget r M (L*H) (‖q‖*H)) *
        target d (r+2) (Fintype.card T) ε)
        (algorithm k P q v r d J H M (fun h ↦ min (2*M) (L*h)) ε) := by
  apply upper _ _ _ _ _ _ _ _ _ _ hg he he' (by omega) hv
  · intro ℓ hℓ i j
    have hv' : ∀ j, ‖group (P ℓ) v i j‖ ≤ M := fun _ ↦ hv _
    exact le_min ((norm_sub_le _ _).trans ((add_le_add (hv' j) (mean_le _ hv')).trans_eq
      (by ring))) (mean_diameter _ (fun a b ↦ (hlip _ _).trans
        (mul_le_mul_of_nonneg_left (hg.mesh _ hℓ i a b) hL)) j)
  · intro t
    rw [← mul_assoc ‖q‖, ← mul_assoc L]
    exact lipschitz_rate r t hM (by positivity) (by positivity)

end CertifiedAttention.Tree
