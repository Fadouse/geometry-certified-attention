module

public import CertifiedAttention.Purchase

/-!
# Buying a Taylor approximation with the coarse summaries

The residual coefficient below includes the factor n for a uniform row
draw. For public keys it and its sums over fine cells are computable without
value probes. We also allow the zero approximation, with no coarse reads.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Price
open Real Finset Program Oracle Block Readout Decoder Node RegularGrid Boxes
open CertifiedAttention.Tree

variable {Q E : Type*} {T D : Type} [Fintype T] [DecidableEq T] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : ℕ} {B θ price : ℝ}

def coeff (P : Layer T) (s : T → ℝ) (r : ℕ) (x : T) :=
  let y := P.enum.symm x
  let μ := avg (group P s y.1)
  exp μ * Taylor.poly r (s x - μ)

def head (s b : T → ℝ) (v : T → E) := (total s)⁻¹ • ∑ i, b i • v i

def residual (s b : T → ℝ) (i : T) :=
  Fintype.card T / total s * (exp (s i)-b i)

omit [DecidableEq T] in
theorem decompose [Nonempty T] (s b : T → ℝ) (v : T → E) :
    softmax s v = head s b v + mean (fun i ↦ residual s b i • v i) := by
  have hn : (Fintype.card T:ℝ) ≠ 0 := by positivity
  simp only [residual,mean,div_eq_mul_inv,mul_smul,sub_smul,← smul_sum,
    sum_sub_distrib,inv_smul_smul₀ hn,smul_sub,head,total,softmax]
  abel

def querySum (q : D → ℝ) (Y : Answer D E r) :=
  let a := normalize Y
  let μ := power (extend a.keys) 1 q 0
  (a.size * exp μ) • evaluate (extend a.mixed) r q (-μ)

omit [Fintype T] in
theorem from_cell (P : Layer T) (k : T → D → ℝ) (q : D → ℝ) (v : T → E)
    (node : Q → Finset T) (id : P.I → Q) (ha : ∀ i, node (id i) = members P i) (i : P.I) :
    querySum q (oracle k r node v (id i)) =
      ∑ j, coeff P (Random.scores k q) r (P.enum ⟨i,j⟩) • group P v i j := by
  let s := group P (Random.scores k q) i
  have hm : power (extend (array (group P k i) (fun _ ↦ (1:ℝ)) (r+1))) 1 q 0 = avg s :=
    (read_cell (array_valid (group P k i) (group P v i) r)
      (array_valid (group P k i) (fun _ ↦ (1:ℝ)) (r+1)) q).1
  rw [querySum,normalize_oracle P k v r node id ha]
  dsimp only [store]
  rw [hm,read_poly (array_valid _ _ _) le_rfl]
  change offset s • weighted _ _ = _
  rw [weighted,offset_mean,smul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul,coeff,Equiv.symm_apply_apply]
  simp only [affine,s,group,Random.scores,zero_add]
  rw [sub_eq_neg_add]

theorem coarse (P : Layer T) (k : T → D → ℝ) (q : D → ℝ) (node : Q → Finset T)
    (ha : ∀ i, ∃ x, node x = members P i) (hc : 1 ≤ price) :
    buys (oracle k r node) (charge node price)
      (head (E:=E) (Random.scores k q) (coeff P (Random.scores k q) r))
      (Fintype.card P.I * price) := by
  choose a h using ha
  let s := Random.scores k q
  let finish := fun y : P.I → Answer D E r ↦ (total s)⁻¹ • ∑ i, querySum q (y i)
  have he : head (E:=E) s (coeff P s r) = fun v ↦ finish (oracle k r node v ∘ a) := by
    funext v
    rw [head,← P.enum.sum_comp,Fintype.sum_sigma]
    simp only [finish,Function.comp_apply,from_cell P k q v node a h]
    rfl
  rw [he]
  apply batch_le
  intro i
  unfold charge
  split <;> simp [hc]

omit [DecidableEq T] in
theorem norm_factor [Nonempty T] (s : T → ℝ) (hs : ∀ i, |s i| ≤ B) :
    0 ≤ Fintype.card T / total s ∧ Fintype.card T / total s ≤ exp B := by
  have hp : 0 < total s := sum_pos (fun _ _ ↦ exp_pos _) univ_nonempty
  refine ⟨by positivity,(div_le_iff₀ hp).mpr ?_⟩
  rw [total,mul_sum]
  have h (i : T) : 1 ≤ exp B * exp (s i) := by
    rw [← exp_add,one_le_exp_iff]
    linarith [(abs_le.mp (hs i)).1]
  simpa using sum_le_sum (s:=univ) (fun i _ ↦ h i)

omit [DecidableEq T] in
theorem bounded_residual [Nonempty T] (b s : T → ℝ) (hs : ∀ i, |s i| ≤ B)
    (h : ∀ i, |exp (s i) - b i| ≤ exp B * θ) (i : T) :
    |residual s b i| ≤ exp (2*B) * θ := by
  obtain ⟨ha,hb⟩ := norm_factor s hs
  rw [residual,abs_mul,abs_of_nonneg ha,two_mul,exp_add,mul_assoc]
  exact mul_le_mul hb (h i) (abs_nonneg _) (exp_pos _).le

omit [DecidableEq T] in
theorem taylor_bound [Nonempty T] (P : Layer T) (s : T → ℝ) (r : ℕ)
    (hs : ∀ i, |s i| ≤ B) (hx : ∀ i j, |dev (group P s i) j| ≤ θ) (i : T) :
    |residual s (coeff P s r) i| ≤ exp (2*B) * Taylor.rem r θ := by
  refine bounded_residual _ _ hs ?_ i
  intro x
  obtain ⟨⟨c,j⟩,rfl⟩ := P.enum.surjective x
  have h : avg (group P s c) ≤ B :=
    (avg_mono fun j ↦ (le_abs_self _).trans (hs (P.enum ⟨c,j⟩))).trans_eq (avg_const _)
  rw [coeff,Equiv.symm_apply_apply]
  change |exp (group P s c j)-exp (avg (group P s c))*Taylor.poly r (dev (group P s c) j)| ≤ _
  rw [← shift_exp (group P s c) j,← mul_sub,abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_mul (exp_le_exp.mpr h) (Taylor.error _ (hx c j)) (abs_nonneg _) (exp_pos _).le

omit [DecidableEq T] in
theorem raw_bound [Nonempty T] (s : T → ℝ) (hs : ∀ i, |s i| ≤ B) (i : T) :
    |residual s 0 i| ≤ exp (2*B) := by
  rw [← mul_one (exp (2*B))]
  refine bounded_residual _ _ hs ?_ i
  intro x
  rw [Pi.zero_apply,sub_zero,abs_of_pos (exp_pos _),mul_one]
  exact exp_le_exp.mpr ((le_abs_self _).trans (hs _))

end CertifiedAttention.Price
