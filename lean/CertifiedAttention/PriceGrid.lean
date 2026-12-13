module

public import CertifiedAttention.Fine

/-!
# A general query on a cubic grid with two prices

Depth zero can use the zero polynomial and skip the node charge entirely.
The other depths use the degree-r Taylor polynomial. The finer partition
is used only for picking rows.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Price
open Finset Real Program RegularGrid Boxes Resolution Oracle
open CertifiedAttention.Tree CertifiedAttention.Lattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G d g r t j a : ℕ} {ε δ M L R β price : ℝ}

def values (a : ℕ) (M L R : ℝ) (v : Rows d g → E) :=
  if a = 0 then Game.bounded M v else Game.smooth M L R v

def vol (d t : ℕ) : ℝ := (↑(2^(d*t):ℕ) : ℝ)

def indexNode (i : RegularGrid.Node d g) := i.val

def fee (price : ℝ) (i : RegularGrid.Node d g) := charge indexNode price i

def width (d : ℕ) (β : ℝ) := √(d:ℝ)*β
def factor (d r : ℕ) (β : ℝ) :=
  exp (2*width d β) * max 1 (Taylor.rem r (Game.H d β))
def variation (d : ℕ) (M L R : ℝ) := 2*M + L*Game.H d R
def constant (d r : ℕ) (β M L R : ℝ) := factor d r β * variation d M L R

theorem factor_pos (d r : ℕ) (β : ℝ) : 0 < factor d r β := by unfold factor; positivity

theorem keys (q : Game.Query d) (hr : 0 ≤ R) (hq : R * ‖q‖ ≤ β) (x : Rows d g) :
    |Random.scores (key R) q.ofLp x| ≤ width d β := by
  have hx : ‖point R x‖ ≤ √(d:ℝ)*R := by
    have h (i : Fin d) : ‖point R x i‖^2 ≤ R^2 := by
      rw [Real.norm_eq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      change |R * mid (x i)| ≤ _
      rw [abs_mul,abs_of_nonneg hr]
      exact mul_le_of_le_one_right hr (mid_le _)
    rw [EuclideanSpace.norm_eq]
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      Real.sqrt_mul (by positivity : (0:ℝ) ≤ d),sqrt_sq hr] using
      sqrt_le_sqrt (sum_le_sum (s:=univ) fun i _ ↦ h i)
  change |Readout.affine q.ofLp 0 (point R x).ofLp| ≤ _
  rw [← Game.query,← Real.norm_eq_abs]
  refine ((innerSL ℝ q).le_opNorm _).trans ?_
  rw [innerSL_apply_norm,width]
  nlinarith only [mul_le_mul_of_nonneg_left hx (norm_nonneg q),
    mul_le_mul_of_nonneg_left hq (sqrt_nonneg (d:ℝ))]

omit [InnerProductSpace ℝ E] in
theorem mesh_values (ha : a ≤ 1) (hm : 0 ≤ M) (hl : 0 ≤ L) (hr : 0 ≤ R)
    (P : Layer (Rows d g)) (mesh : ∀ i x y, ‖group P (point R) i x - group P (point R) i y‖ ≤
      Game.H d R * scale j) (v : Rows d g → E) (hv : values a M L R v) (i : P.I) (x y : P.J i) :
    ‖group P v i x - group P v i y‖ ≤ variation d M L R * scale j ^ a := by
  have hh : 0 ≤ Game.H d R := by unfold Game.H; positivity
  by_cases h : a=0
  · simp only [values,h,ite_true] at hv
    rw [h,pow_zero,mul_one,variation]
    exact (norm_sub_le _ _).trans ((add_le_add (hv _) (hv _)).trans (by
      linarith [mul_nonneg hl hh]))
  · simp only [values,ite_eq_right h] at hv
    rw [show a=1 by omega,pow_one,variation]
    exact (hv.2 _ _).trans ((mul_le_mul_of_nonneg_left (mesh i x y) hl).trans (by
      nlinarith [mul_nonneg hm (scale_pos j).le]))

def nodeCost (d t : ℕ) (price : ℝ) := if t=0 then 0 else vol d t * price

theorem control (r : ℕ) (q : Game.Query d) (hd : 0 < d) (hr : 0 ≤ R) (hb : 0 ≤ β)
    (hq : R * ‖q‖ ≤ β) (hc : 1 ≤ price) (ht : t ≤ G) :
    let k := key (d:=d) (g:=2^G) R
    let s := Random.scores k q.ofLp
    ∃ b, buys (Game.data r R) (fee price) (head (E:=E) s b) (nodeCost d t price) ∧
      ∀ i, |residual s b i| ≤ factor d r β * scale t^(r+1) := by
  let k := key (d:=d) (g:=2^G) R
  let s := Random.scores k q.ofLp
  have hs : ∀ i, |s i| ≤ width d β := keys q hr hq
  by_cases h : t=0
  · refine ⟨0,?_,fun i ↦ (raw_bound s hs i).trans ?_⟩
    · have he : head (E:=E) s 0 = fun _ ↦ 0 := by funext v; simp [head]
      change buys _ _ (head s 0) _
      rw [he,nodeCost,ite_eq_left h]
      exact free _
    · simp only [h,scale,pow_zero,inv_one,one_pow,mul_one,factor]
      exact le_mul_of_one_le_right (exp_pos _).le (le_max_left _ _)
  obtain ⟨P,hg,ha⟩ := layers G hd hr
  have hdt := Nat.mul_le_mul_left d ht
  have mesh := hg.mesh (d*t) hdt
  rw [sweep hd] at mesh
  have hx := Random.score_cap t q hq _ mesh
  refine ⟨coeff (P (d*t)) s r,?_,fun i ↦ (taylor_bound _ s r hs hx i).trans ?_⟩
  · obtain ⟨alg,hAlg⟩ := coarse (E:=E) (r:=r) (P (d*t)) k q.ofLp indexNode
      (fun i ↦ ⟨⟨_,ha _ i⟩,rfl⟩) hc
    refine ⟨alg,fun v ↦ ⟨(hAlg v).1,(hAlg v).2.trans ?_⟩⟩
    rw [nodeCost,ite_eq_right h,vol]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hg.count _ hdt)) (by linarith)
  · rw [factor,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((rem_scale _ _ (show 0 ≤ Game.H d β by unfold Game.H; positivity)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (scale_pos _).le _)))
      (exp_pos _).le

theorem level (rand : Bool) (r : ℕ) (q : Game.Query d)
    (hd : 0 < d) (ha : a ≤ 1) (hr : 0 ≤ R) (hb : 0 ≤ β)
    (hm : 0 ≤ M) (hl : 0 ≤ L) (hq : R * ‖q‖ ≤ β) (hc : 1 ≤ price)
    (ht : t ≤ G) (hj : j ≤ G) (he : 0 < ε)
    (h : (constant d r β M L R * scale t^(r+1) * scale j^a)^2 ≤
      ε^2 * (if rand then vol d j * δ else 1)) :
    attainable rand (Game.data r R) (fee price)
      (values (E:=E) (g:=2^G) a M L R) (Game.targetValue R q) ε δ
      (nodeCost d t price + 2 * vol d j) := by
  let k := key (d:=d) (g:=2^G) R
  let s := Random.scores k q.ofLp
  have hs : Game.targetValue (g:=2^G) (E:=E) R q = softmax s := by
    unfold Game.targetValue
    rw [show (innerSL ℝ q ∘ point R) = s from funext fun i ↦ Game.query q (point R i)]
  rw [hs]
  obtain ⟨b,hb₁,hb₂⟩ := control (E:=E) r q hd hr hb hq hc ht
  obtain ⟨P,hg,hP⟩ := layers G hd hr
  have hdj := Nat.mul_le_mul_left d hj
  have mesh := hg.mesh _ hdj
  rw [sweep hd] at mesh
  have hf : 0 ≤ factor d r β * scale t^(r+1) :=
    mul_nonneg (factor_pos _ _ _).le (pow_nonneg (scale_pos _).le _)
  have hrows : ∀ i : Rows d (2^G), ∃ j, indexNode j = {i} :=
    fun i ↦ ⟨⟨{i},singleton_box i⟩,rfl⟩
  have hb' : (factor d r β * scale t^(r+1) * (variation d M L R * scale j^a))^2 ≤
      ε^2 * (if rand then vol d j * δ else 1) := by
    refine le_trans (le_of_eq ?_) h
    rw [constant]
    ring
  refine mono (fine rand k indexNode hrows s b (P (d*j)) _ hb₁ hb₂ hf
    (mesh_values ha hm hl hr _ mesh) (m:=2^(d*j)) (by positivity) he hb') ?_
  have hy : (Fintype.card (P (d*j)).I:ℝ) ≤ vol d j := Nat.cast_le.mpr (hg.count _ hdj)
  have hz : (draws rand (2^(d*j)):ℝ) ≤ vol d j := by
    unfold draws vol
    split <;> simp
  linarith

theorem exact (rand : Bool) (r : ℕ) (q : Game.Query d) (V : (Rows d (2^G) → E) → Prop)
    (he : 0 ≤ ε) (hd : 0 ≤ δ) :
    attainable rand (Game.data r R) (fee price) V (Game.targetValue R q) ε δ (vol d G) := by
  have hn : (Fintype.card (Rows d (2^G)):ℝ) = vol d G := by
    simp [Rows,vol,← pow_mul,Nat.mul_comm d G]
  rw [← hn]
  exact Price.scan _ (key R) indexNode (fun i ↦ ⟨⟨{i},singleton_box i⟩,rfl⟩) _ _ he hd

end CertifiedAttention.Price
