module

public import CertifiedAttention.Program
public import CertifiedAttention.Isotropic

/-!
# Boundary cases and learned representations

The degree in Theorem 6 is fixed. A growing root summary can instead
certify arbitrarily small error at a bounded score radius. The cubic
stopping assumption in Corollary 7 also matters: at a two-point cell
the first-order observations suffice for exact recovery.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Boundaries
open Finset Real Block Level Taylor

def order (T : ℝ) := ⌈4*T / log T⌉₊

theorem rem_bound {θ T : ℝ} (hθ : 0 ≤ θ) (ht : 1 < T)
    (hs : (2*θ)^2 ≤ T) (j : ℕ) (hj : order T ≤ j) :
    rem j θ ≤ exp θ * exp (-(3*T/2)) := by
  have ht' : 0 < T := by linarith
  have hp : 0 < √T := sqrt_pos_of_pos ht'
  have hl := log_pos ht
  have hn : 4*T/log T ≤ ((j+1:ℕ):ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (hj.trans (Nat.le_succ _)))
  rw [div_le_iff₀ hl] at hn
  have hb : 2*θ ≤ √T := (Real.le_sqrt (by positivity) ht'.le).mpr hs
  have he := mul_le_mul_of_nonneg_right hb hp.le
  rw [Real.mul_self_sqrt ht'.le] at he
  rw [rem,mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  calc
    _ = ((θ * √T)^(j+1)/(j+1).factorial) / (√T)^(j+1) := by rw [mul_pow]; field_simp
    _ ≤ exp (θ * √T) / (√T)^(j+1) := div_le_div_of_nonneg_right
      (pow_div_factorial_le_exp (θ * √T) (by positivity) _) (by positivity)
    _ = exp (θ * √T - ((j+1:ℕ):ℝ) * (log T/2)) := by
      rw [exp_sub,← log_sqrt ht'.le,← log_pow,exp_log (by positivity)]
    _ ≤ _ := exp_le_exp.mpr (by linarith)

/-- The threshold depends on fixed M and θ only. -/
theorem root_budget {M θ T : ℝ} (hm : 0 ≤ M) (hθ : 0 ≤ θ) (ht : 1 < T)
    (hs : (2*θ)^2 ≤ T) (hc : 12*M + 2*θ ≤ T) :
    budget (order T) M (2*M) θ ≤ exp (-T) := by
  have h := rem_bound hθ ht hs
  have hp : 6*M ≤ exp (T/2-θ) := by linarith [add_one_le_exp (T/2-θ)]
  rw [budget]
  refine (add_le_add (mul_le_mul_of_nonneg_left (h _ (Nat.le_succ _)) (by positivity))
      (mul_le_mul_of_nonneg_left (h _ le_rfl) (by positivity))).trans ?_
  calc
    _ = (6*M) * (exp θ * exp (-(3*T/2))) := by ring
    _ ≤ exp (T/2-θ) * (exp θ * exp (-(3*T/2))) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    _ = _ := by rw [← exp_add,← exp_add]; congr 1; ring

theorem growing_degree {M θ ε : ℝ} (hm : 0 ≤ M) (hθ : 0 ≤ θ) (he : 0 < ε)
    (ht : 1 < log (ε⁻¹)) (hs : (2*θ)^2 ≤ log (ε⁻¹))
    (hc : 12*M + 2*θ ≤ log (ε⁻¹)) :
    budget (order (log (ε⁻¹))) M (2*M) θ ≤ ε := by
  simpa only [exp_neg,exp_log (inv_pos.mpr he),inv_inv] using root_budget hm hθ ht hs hc

variable {K E : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

def pair (c h : K) (b : Bool) := if b then c+h else c-h

theorem pair_mean (c h : K) : mean (pair c h) = c := by
  simp [mean,pair]
  module

theorem exact_pair (c h : K) (hh : h ≠ 0) (v : Bool → E) :
    let a := response id (fun b ↦ innerSL ℝ h (pair c h b)) v
    v true = mean v + (‖h‖^2)⁻¹ • a ∧ v false = mean v - (‖h‖^2)⁻¹ • a := by
  have hn : ‖h‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hh)
  have h₁ : pair c h true - mean (pair c h) = h := by simp [pair_mean,pair]
  have h₂ : pair c h false - mean (pair c h) = -h := by simp [pair_mean,pair]
  have ha : response id (fun b ↦ innerSL ℝ h (pair c h b)) v =
      ‖h‖^2 • ((2:ℝ)⁻¹ • (v true - v false)) := by
    rw [Level.mixed]
    rw [mean, Fintype.card_bool, Nat.cast_ofNat, Fintype.sum_bool]
    simp only [h₁,h₂,map_neg,innerSL_apply_apply,real_inner_self_eq_norm_sq]
    module
  rw [ha]
  dsimp only
  rw [inv_smul_smul₀ hn]
  simp only [mean,Fintype.card_bool,Fintype.sum_bool,Nat.cast_ofNat]
  constructor <;> module

variable {H I : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem projected_values (h : I → H) (k : H →L[ℝ] K) (v : H →L[ℝ] E)
    {γ : ℝ} (hg : 0 < γ)
    (hl : ∀ i j, γ * ‖h i - h j‖ ≤ ‖k (h i - h j)‖) (i j : I) :
    ‖v (h i) - v (h j)‖ ≤ (‖v‖ / γ) * ‖k (h i) - k (h j)‖ := by
  rw [← map_sub,← map_sub]
  refine (v.le_opNorm _).trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ hg]
  linarith [mul_le_mul_of_nonneg_left (hl i j) (norm_nonneg v)]

theorem collision (k : H →L[ℝ] K) (v : H →L[ℝ] E) {x y : H}
    (hk : k (x-y) = 0) (hv : v (x-y) ≠ 0) (L : ℝ) :
    L * ‖k x - k y‖ < ‖v x - v y‖ := by
  rw [← map_sub,← map_sub,hk,norm_zero,mul_zero]
  exact norm_pos_iff.mpr hv

open CertifiedAttention.Tree in
omit [NormedSpace ℝ E] [NormedSpace ℝ H] in
theorem regular_image [Fintype I] (k : I → H) (P : ℕ → Layer I) {d b J : ℕ}
    {r L : ℝ} (hg : Regular k P d b J r) (f : H → E) (hl : 0 ≤ L)
    (hf : ∀ x y, ‖f x - f y‖ ≤ L * ‖x-y‖) :
    Regular (f ∘ k) P d b J (L*r) := by
  refine ⟨hg.dim,hg.size,hg.count,fun ℓ h i j m ↦ ?_⟩
  rw [diameter,mul_assoc]
  exact (hf _ _).trans (mul_le_mul_of_nonneg_left (hg.mesh ℓ h i j m) hl)

section Diagnostics
variable {T D : Type*} [Fintype T] [Fintype D]
open Recovery

/-- Full row rank permits decoding all rows, whatever their values. -/
theorem full_row_rank (F : D → T → ℝ)
    (h : (Matrix.of fun i j ↦ F j i).rank = Fintype.card T) :
    ∃ restore : (D → E) → T → E, ∀ v : T → E, restore (observe F v) = v := by
  classical
  have surj : Function.Surjective (fit F) := by
    intro p
    obtain ⟨a,ha⟩ := Matrix.mulVec_surjective_iff_rank_eq_card.mpr h p
    refine ⟨a,?_⟩
    funext i
    simpa [fit, Matrix.mulVec, dotProduct, mul_comm] using congrFun ha i
  choose a ha using fun i : T ↦ surj (Pi.single i 1)
  refine ⟨fun y i ↦ output (a i) y, ?_⟩
  intro v
  funext i
  change output (a i) (observe F v) = v i
  rw [predict, ha]
  simp [output, Pi.single_apply, ite_smul]

/-- A full-row-rank first-order feature matrix has enough columns that
the dense mixed array is at least as large as the raw values. -/
theorem mixed_size (F : Option D → T → ℝ)
    (h : (Matrix.of fun i j ↦ F j i).rank = Fintype.card T) (channels : ℕ) :
    Fintype.card T * channels ≤ (Fintype.card D + 1) * channels := by
  have hw := (Matrix.of fun i j ↦ F j i).rank_le_card_width
  rw [h, Fintype.card_option] at hw
  exact Nat.mul_le_mul_right channels hw

theorem zero_risk {S : Type*} (F : D → T → ℝ) (p : T → ℝ) (side : (T → E) → S)
    (h : (Matrix.of fun i j ↦ F j i).rank = Fintype.card T) {M : ℝ} (hm : 0 ≤ M) :
    IsLeast (risks F p side M) 0 := by
  obtain ⟨restore,hr⟩ := full_row_rank (E:=E) F h
  refine ⟨⟨fun y _ ↦ output p (restore y), fun v _ ↦ by simp [hr]⟩,?_⟩
  rintro r ⟨decode,hd⟩
  exact (norm_nonneg _).trans (hd 0 fun _ ↦ by simpa)

open CertifiedAttention.Symmetric in
theorem symmetric_mass [Nonempty T] (x : T → ℝ) (σ : T ≃ T)
    (hs : ∀ i, x (σ i) = -x i) {θ : ℝ} (ht : 0 < θ) (hx : ∀ i, |x i| ≤ θ) :
    CertifiedAttention.Symmetric.mass x / Fintype.card T ≤ 1 + Node.avg (fun i ↦ x i ^ 2) * ((cosh θ - 1)/θ^2) := by
  have hc : 0 < (Fintype.card T:ℝ) := by positivity
  have he : (cosh θ - 1) / θ^2 = psi θ := by rw [cosh_remainder]; field_simp
  have hsum : ∑ i, (cosh (x i)-1) ≤ (∑ i, x i^2) * psi θ := by
    rw [sum_mul]
    exact sum_le_sum fun i _ ↦ by
      rw [cosh_remainder]
      exact mul_le_mul_of_nonneg_left (psi_mono (hx i)) (sq_nonneg _)
  simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at hsum
  rw [he, even_mass x σ hs, Node.avg]
  field_simp
  linarith
end Diagnostics

open Attention in
/-- On constant values (7) can be tight, while (8) is exact for any polynomial. -/
theorem constant_values {I : Type*} {J : I → Type*}
    [Fintype I] [Nonempty I] [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)]
    (s : ∀ i, J i → ℝ) {u : I → ℝ} (hu : ∀ i, z (s i) ≤ u i)
    (c : E) (P : ℝ → ℝ) :
    let v := fun i (_ : J i) ↦ c
    dense s v = c ∧ first s v u = (base s / total s u) • c ∧ estimate s v P u = c ∧
      ‖dense s v - first s v u‖ = ‖c‖ * (1 - base s / total s u) := by
  let v := fun i (_ : J i) ↦ c
  have ht := (mass_pos s).trans_le (mass_le s hu)
  have ha : base s ≤ total s u := sum_le_sum fun i _ ↦ le_mul_of_one_le_right
    (offset_pos _).le ((z_ge_one _).trans (hu i))
  have zero (Q : ℝ → ℝ) (i : I) : response Q (s i) (v i) = 0 := by
    simp [v,response,mean_const,weighted]
  have hd : dense s v = c := by
    simp only [dense,Attention.numerator,v, ← sum_smul]
    exact inv_smul_smul₀ (mass_pos s).ne' _
  have hf : first s v u = (base s / total s u) • c := by
    simp only [first,zero,add_zero,v,mean_const, ← sum_smul, smul_smul,base,div_eq_inv_mul]
  refine ⟨hd,hf,?_,?_⟩
  · simp only [estimate,term,zero,add_zero,v,mean_const,smul_smul, ← sum_smul]
    rw [← smul_smul]
    exact inv_smul_smul₀ ht.ne' _
  · change ‖dense s v - first s v u‖ = _
    have sub (a : ℝ) : c - a • c = (1-a) • c := by rw [sub_smul,one_smul]
    rw [hd,hf,sub,norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ((div_le_one ht).mpr ha)), mul_comm]

section RootTest
open Oracle Program Adaptive
variable {T D Q : Type*} [Fintype T] [Fintype D] [DecidableEq D]

/-- The three unnormalized moment entries used in Figure 8(b). -/
def coordinateGap (j : D) (a : Answer D ℝ 1) : ℝ :=
  let f := ContinuousLinearMap.id ℝ ℝ
  let square : Index D (1+1) := ⟨fun i ↦ if i = j then 2 else 0, by simp⟩
  a.2.2.2.1 f f - 2 * a.2.2.1 (unitIndex j) + a.2.1 square

theorem coordinate_gap (k : T → D → ℝ) (v : T → ℝ) (j : D)
    (node : Q → Finset T) (root : Q) (h : node root = univ) :
    coordinateGap j (oracle k 1 node v root) = ∑ i, (v i - k i j)^2 := by
  have sq (x : D → ℝ) : Readout.mon (fun i ↦ if i = j then 2 else 0) x = x j ^ 2 := by
    rw [Readout.mon,prod_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · simp
  simp only [coordinateGap,oracle,h,keySum,vectorRead,ContinuousLinearMap.id_apply,
    coordinate,sq,smul_eq_mul,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ by ring

/-- With public keys, a zero gap identifies the scalar value on every
row. The one-probe test returns no answer on other inputs. -/
theorem coordinate_test (k : T → D → ℝ) (s : T → ℝ) (j : D)
    (node : Q → Finset T) (root : Q) (h : node root = univ) :
    ∃ alg : Strategy Q (Answer D ℝ 1) (Option ℝ), ∀ v : T → ℝ,
      let o := oracle k 1 node v
      cost o alg = 1 ∧
      run o alg = if v = (fun i ↦ k i j) then some (Tree.softmax s v) else none := by
  refine ⟨.ask root (fun a ↦ .stop (if coordinateGap j a = 0 then
    some (Tree.softmax s (fun i ↦ k i j)) else none)), fun v ↦ ⟨rfl, ?_⟩⟩
  have hg : (∑ i, (v i - k i j)^2) = 0 ↔ v = (fun i ↦ k i j) := by
    rw [sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)]
    simp [funext_iff,sub_eq_zero]
  simp only [run,coordinate_gap k v j node root h,hg]
  split
  · next hv => rw [hv]
  · rfl

open Strips Hidden CertifiedAttention.Lattice in
/-- With just the mandatory arrays, the root cannot distinguish k₁ from
k₁ + F/g. Here g is a multiple of four and F uses two leading bits. -/
theorem root_pair (d m : ℕ) [NeZero m] :
    let g : ℕ := 1 * (2^2*m)
    let v := fun x : Full d 2 1 m ↦ key 1 x 0
    let w := Strips.values (m:=m) (s:=2) (d:=d) (o:=1) (1/(g:ℝ)) (fun _ ↦ 1) (plus _)
    (∀ i, |v i + w i| ≤ 1) ∧
    (read (key 1) 1 univ (v+w)).1 = (read (key 1) 1 univ v).1 ∧
    dense (score 1) (v+w) = dense (score 1) v + tanh (1/2) * tanh (1/4) / g := by
  intro g v w
  have hm := Nat.pos_of_ne_zero (NeZero.ne m)
  have hg : 0 < (g:ℝ) := by unfold g; positivity
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · have hw : |w i| ≤ 1/(g:ℝ) := value_bound (by positivity) le_rfl _ (by simp) _ _
    refine (abs_add_le _ _).trans ((add_le_add_right hw _).trans ?_)
    have hi : ((i 0).val:ℝ)+1 ≤ g := by exact_mod_cast (i 0).isLt
    change |1 * mid (i 0)| + 1/(g:ℝ) ≤ 1
    rw [one_mul, mid, abs_div, abs_of_pos hg, ← add_div, div_le_iff₀ hg, Grid.coord]
    rw [← le_sub_iff_add_le,abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (i 0).val]
  · funext ν
    have h := coarse_moment (enum d 2 1 m) (family d 2 1 m (1/(g:ℝ)) (fun _ ↦ 1)) (key 1) 1
      (annihilation _ _ _ (by decide)) (P:=univ) (fun _ _ _ _ ↦ mem_univ _) (plus _) ν
    simp only [Oracle.read,Pi.add_apply,add_mul,sum_add_distrib,w,values,h,add_zero]
  · have hs := respond (enum d 2 1 m) (family d 2 1 m (1/(g:ℝ)) (fun _ ↦ 1)) (score 1)
      (height _ _ _) (plus _)
    have hz : 0 < ∑ i : Rest d 2 m, exp (residual (1 / ↑(1:ℕ)) i) :=
      sum_pos (fun _ _ ↦ exp_pos _) univ_nonempty
    simp only [Adaptive.response, plus, digit, ite_true,one_mul, ← sum_mul,
      normalized, tilted,mul_one,div_self hz.ne'] at hs
    have he : dense (score 1) (v+w) = dense (score 1) v + dense (score 1) w := by
      simp only [dense,Pi.add_apply,mul_add,sum_add_distrib,add_div]
    rw [he,show dense (score 1) w = _ from hs]
    norm_num [Strips.response,Fin.prod_univ_succ,place]
    ring

end RootTest

end CertifiedAttention.Boundaries
