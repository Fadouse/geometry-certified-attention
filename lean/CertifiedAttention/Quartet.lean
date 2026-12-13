module

public import CertifiedAttention.ProductBound

/-!
# A partition of product leaves into four-row groups

Each quartet fixes all coordinates except the leading bits on two axes.
Its mixed moments through degree one vanish and its conditional response
is the same for every choice of the fixed digits.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Quartet
open Finset Real Hidden Oracle CertifiedAttention.Lattice

abbrev Full (d o m : ℕ) := Rows (d+2) (o*(2*m))
abbrev Fixed (d m : ℕ) := (Fin m × Fin m) × Rows d (2*m)
abbrev Group (d o m : ℕ) := Rows (d+2) o × Fixed d m
abbrev Quad := Bits 2 × Unit

variable {d o m : ℕ}

def join (b : Bool) (i : Fin m) : Fin (2*m) := finProdFinEquiv (finTwoEquiv.symm b,i)
def part (i : Fin (2*m)) := (finProdFinEquiv.symm i).2
def bit (i : Fin (2*m)) := finTwoEquiv (finProdFinEquiv.symm i).1

theorem join_bit (i : Fin (2*m)) : join (bit i) (part i) = i := by
  simp [join,bit,part]
  exact finProdFinEquiv.apply_symm_apply i

def inner (z : Fixed d m) (b : Bits 2) : Rows (d+2) (2*m) :=
  Fin.cons (join (b 0) z.1.1) (Fin.cons (join (b 1) z.1.2) z.2)

def fixed (x : Rows (d+2) (2*m)) : Fixed d m :=
  ((part (x 0),part (x 1)), fun i ↦ x i.succ.succ)
def bits (x : Rows (d+2) (2*m)) : Bits 2 := ![bit (x 0),bit (x 1)]

theorem unpack (z : Fixed d m) (b : Bits 2) :
    fixed (inner z b) = z ∧ bits (inner z b) = b := by
  constructor
  · simp [fixed,inner,part,join]
  · funext i
    fin_cases i <;> simp [bits,inner,bit,join]

theorem repack (x : Rows (d+2) (2*m)) : inner (fixed x) (bits x) = x := by
  funext i
  cases i using Fin.cases with
  | zero => simp [inner,fixed,bits,join_bit]
  | succ i =>
    cases i using Fin.cases with
    | zero => simp [inner,fixed,bits,join_bit]
    | succ i => simp [inner,fixed]

def localEquiv (d m : ℕ) : Fixed d m × Quad ≃ Rows (d+2) (2*m) where
  toFun z := inner z.1 z.2.1
  invFun x := (fixed x,bits x,())
  left_inv := by rintro ⟨z,b,_⟩; simp [(unpack z b).1,(unpack z b).2]
  right_inv := repack

def enum (d o m : ℕ) : Group d o m × Quad ≃ Full d o m :=
  (Equiv.prodAssoc _ _ _).trans
    (((Equiv.refl _).prodCongr (localEquiv d m)).trans (layer (d+2) o (2*m)))

theorem as_layer (c : Group d o m) (b : Bits 2) (y : Unit) :
    enum d o m (c,b,y) = layer (d+2) o (2*m) (c.1,inner c.2 b) := rfl

theorem leaf_coarse {P : Finset (Full d o m)} (h : Coarse (layer (d+2) o (2*m)) P) :
    Coarse (enum d o m) P := by
  rintro c ⟨b,_⟩ ⟨b',_⟩
  rw [as_layer,as_layer]
  exact h _ _ _

theorem mid0 (c : Group d o m) (b : Bits 2) (y : Unit) :
    mid (enum d o m (c,b,y) 0) =
      mid (c.1 0) + (digit (b 0)/2 + mid c.2.1.1 / 2) / o := by
  rw [as_layer,layer_apply,mid_pair]
  simp [inner,join,mid_pair,mid_bit]

theorem mid1 (c : Group d o m) (b : Bits 2) (y : Unit) :
    mid (enum d o m (c,b,y) 1) =
      mid (c.1 1) + (digit (b 1)/2 + mid c.2.1.2 / 2) / o := by
  rw [as_layer,layer_apply,mid_pair]
  simp [inner,join,mid_pair,mid_bit]

theorem midS (c : Group d o m) (b : Bits 2) (y : Unit) (i : Fin d) :
    mid (enum d o m (c,b,y) i.succ.succ) =
      mid (c.1 i.succ.succ) + mid (c.2.2 i) / o := by
  rw [as_layer,layer_apply,mid_pair]; simp [inner]

theorem affine (R : ℝ) (c : Group d o m) (y : Unit) :
    Affine (fun b ↦ key R (enum d o m (c,b,y))) := by
  intro i
  cases i using Fin.cases with
  | zero =>
    refine ⟨R*(mid (c.1 0)+mid c.2.1.1/2/o), ![R/2/o,0],fun b ↦ ?_⟩
    simp [key,mid0,field,Fin.sum_univ_two]; ring
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      refine ⟨R*(mid (c.1 1)+mid c.2.1.2/2/o), ![0,R/2/o], fun b ↦ ?_⟩
      change R * mid (enum d o m (c,b,y) 1) = _
      simp [mid1,field,Fin.sum_univ_two]; ring
    | succ i =>
      refine ⟨R*(mid (c.1 i.succ.succ)+mid (c.2.2 i)/o),fun _ ↦ 0,fun b ↦ ?_⟩
      simp [key,midS,field]

def wave (M : ℝ) : Group d o m → Quad → ℝ := pattern M (fun _ ↦ 1)

theorem vanish_one (R M : ℝ) : Vanish (enum d o m) (wave M) (key R) 1 :=
  vanish _ _ _ _ (by norm_num) (affine R)

def score {g : ℕ} (β : ℝ) (x : Rows (d+2) g) := β / √2 * (mid (x 0) + mid (x 1))

def diagonal (d : ℕ) (β R : ℝ) : Fin (d+2) → ℝ :=
  Fin.cons (β/(R*√2)) (Fin.cons (β/(R*√2)) (fun _ ↦ 0))

def lower (u : ℝ) := tanh (u/(2*√2))^2

theorem norm_query {R : ℝ} (hr : 0 < R) (β : ℝ) (d : ℕ) :
    R^2 * (∑ i, diagonal d β R i ^ 2) = β^2 := by
  simp [diagonal, Fin.sum_univ_succ, div_pow, mul_pow]
  field_simp
  ring

theorem logits {g : ℕ} {R : ℝ} (hr : 0 < R) (β : ℝ) (x : Rows (d+2) g) :
    Symmetric.score (key R) (diagonal d β R) x = score β x := by
  simp [Symmetric.score,score,diagonal,Fin.sum_univ_succ,key]
  field_simp

theorem signal_four (β M : ℝ) :
    Signal (enum d o m) (wave M) (score β) (M * lower (β/o)) := by
  let a := fun c : Group d o m ↦ β / √2 * (mid (c.1 0) + mid (c.1 1) +
    (mid c.2.1.1 + mid c.2.1.2)/2/o)
  have h (c : Group d o m) (b : Bits 2) (y : Unit) :
      score β (enum d o m (c,b,y)) = a c + field (fun _ ↦ β/o/(2*√2)) b + 0 := by
    rw [score,mid0,mid1,field,Fin.sum_univ_two]
    unfold a
    ring
  simpa [wave,tilted,lower,Fin.prod_univ_two,sq] using
    signal (enum d o m) M (fun _ ↦ 1) (score β) a (fun _ ↦ 0) (fun _ ↦ β/o/(2*√2)) h

end CertifiedAttention.Quartet
