module

public import CertifiedAttention.Sandwich
public import CertifiedAttention.Smooth

/-!
# Realizing the regular layers by cyclic grid nodes

At each depth one may use the last completed coordinate sweep. The resulting
layers use only actual tree nodes and meet the same bounds with c₀ = 4√d.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.RegularGrid
open Real Finset CertifiedAttention.Tree ProductGrid CertifiedAttention.Lattice

variable {d g o a G : ℕ} {R : ℝ}

def point (R : ℝ) (x : Rows d g) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (key R x)

theorem point_dist (R : ℝ) (x y : Rows d g) :
    ‖point R x - point R y‖ = Strips.distance (key R x) (key R y) := by
  rw [EuclideanSpace.norm_eq, Strips.distance]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

theorem mesh (hr : 0 ≤ R) (c : Rows d o) (x y : Rows d a) :
    ‖point R (layer d o a (c,x)) - point R (layer d o a (c,y))‖ ≤
      √(d:ℝ) * (2*R/o) := by
  have hi (i : Fin d) :
      (key R (layer d o a (c,x)) i - key R (layer d o a (c,y)) i)^2 ≤ (2*R/o)^2 := by
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [key,key,layer_apply,layer_apply,mid_pair,mid_pair,← mul_sub,
      add_sub_add_left_eq_sub,← sub_div,abs_mul,abs_of_nonneg hr,abs_div,Nat.abs_cast]
    have hd := (abs_sub _ _).trans (add_le_add (mid_le (x i)) (mid_le (y i)))
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hd (by positivity : 0 ≤ (o:ℝ)))
      hr).trans_eq (by ring)
  rw [point_dist,Strips.distance]
  have h := sqrt_le_sqrt (sum_le_sum (s:=univ) fun i _ ↦ hi i)
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Real.sqrt_mul (by positivity :
    (0:ℝ) ≤ d),sqrt_sq (by positivity : 0 ≤ 2*R/o)] using h

/-- At an intermediate depth the first k axes have been split once more. -/
def Box (P : Finset (Rows d g)) :=
  P.Nonempty ∧ ∃ (n k : ℕ) (z : Fin d → ℕ), ∀ x,
    x ∈ P ↔ ∀ i, (x i).val / (if i.val < k then 2^n else 2^(n+1)) = z i

abbrev Node (d g : ℕ) := {P : Finset (Rows d g) // Box P}

theorem box_cyclic (P : Node d g) : Cyclic P.val := by
  obtain ⟨n,k,z,h⟩ := P.property.2
  refine ⟨n,fun i ↦ if i.val < k then 2^n else 2^(n+1),z,fun i ↦ ?_,h⟩
  dsimp only
  split <;> simp

theorem singleton_box (x : Rows d g) : Box {x} := by
  refine ⟨singleton_nonempty _,0,d,fun i ↦ (x i).val,fun y ↦ ?_⟩
  simp only [mem_singleton, ite_eq_left (Fin.isLt _), pow_zero,Nat.div_one,Fin.val_inj]
  exact funext_iff

theorem cyclic_leaf (c : Rows d o) (ha : ∃ n : ℕ, a = 2^n) : Box (leaf a c) := by
  obtain ⟨n,hn⟩ := ha
  have hi : NeZero a := ⟨by rw [hn]; positivity⟩
  refine ⟨univ_nonempty.image _,n,d,fun i ↦ (c i).val,?_⟩
  simp only [ite_eq_left (Fin.isLt _), ← hn]
  intro x
  obtain ⟨⟨b,y⟩,rfl⟩ := (layer d o a).surjective x
  constructor
  · intro h
    obtain ⟨z,_,hz⟩ := mem_image.mp h
    have he : c = b := congrArg Prod.fst ((layer d o a).injective hz)
    subst b
    exact layer_div c y
  · intro h
    have he : b = c := funext fun i ↦ Fin.ext ((layer_div b y i).symm.trans (h i))
    exact mem_image.mpr ⟨y,mem_univ _,by rw [he]⟩

def members {T : Type*} [DecidableEq T] (P : Layer T) (i : P.I) :=
  univ.image (fun j ↦ P.enum ⟨i,j⟩)

def Allow (P : Layer (Rows d g)) := ∀ i, Box (members P i)

theorem cut (hr : 0 ≤ R) (hg : g = o*a) (ho : 0 < o) (ha : ∃ n : ℕ, a = 2^n) :
    ∃ P : Layer (Rows d g), Allow P ∧ Fintype.card P.I = o^d ∧
      ∀ i j l, ‖group P (point R) i j - group P (point R) i l‖ ≤ √(d:ℝ) * (2*R/o) := by
  subst g
  have hi : NeZero o := ⟨ho.ne'⟩
  have hj : NeZero a := ⟨by obtain ⟨n,rfl⟩ := ha; positivity⟩
  exact ⟨partition d o a,fun c ↦ cyclic_leaf c ha,by change Fintype.card (Rows d o) = o^d; simp [Rows],fun c ↦ mesh hr c⟩

theorem depth {ℓ : ℕ} (hd : 0 < d) (hr : 0 ≤ R) :
    √(d:ℝ) * (2*R/↑((2:ℕ)^(ℓ/d))) ≤ diameter (4*√(d:ℝ)*R) d ℓ := by
  let t := ℓ/d
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have ht : (ℓ:ℝ) / d ≤ ↑(t+1:ℕ) := by
    rw [div_le_iff₀ hd']
    exact_mod_cast (Nat.lt_mul_div_succ ℓ hd).le.trans_eq (Nat.mul_comm _ _)
  have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (neg_le_neg ht)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ 4*√(d:ℝ)*R))
  rw [Real.rpow_neg (by norm_num),Real.rpow_natCast,pow_succ]
  simp only [t,Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem layers (G : ℕ) (hd : 0 < d) (hr : 0 ≤ R) :
    ∃ P : ℕ → Layer (Rows d (2^G)), Regular (point R) P d 1 (d*G) (4*√(d:ℝ)*R) ∧
      ∀ ℓ, Allow (P ℓ) := by
  let t := fun ℓ : ℕ ↦ min (ℓ/d) G
  have hg (ℓ : ℕ) : 2^G = 2^(t ℓ) * 2^(G-t ℓ) := by
    rw [← pow_add, Nat.add_sub_of_le (min_le_right _ _)]
  choose P hp hc hm using fun ℓ ↦ cut (d:=d) hr (hg ℓ) (by positivity) ⟨_,rfl⟩
  refine ⟨P, ⟨hd,?_,?_,?_⟩,hp⟩
  · simp [Rows, ← pow_mul, Nat.mul_comm d G]
  · intro ℓ _
    rw [hc, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num)
      ((Nat.mul_le_mul_right _ (min_le_left _ _)).trans (Nat.div_mul_le_self _ _))
  · intro ℓ hℓ i j l
    have ht : t ℓ = ℓ/d := min_eq_left (Nat.div_le_of_le_mul hℓ)
    refine (hm _ i j l).trans ?_
    rw [ht]
    exact depth hd hr

end CertifiedAttention.RegularGrid
