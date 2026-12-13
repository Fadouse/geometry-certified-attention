module

public import CertifiedAttention.Menu

/-!
# A finite alphabet for a table of vector moments

Codes store rounded ordinates on a common grid. The rectangular index set
costs (h+1)^d entries, including unused multi-indices. Its cardinality gives
an embedding into binary choices on disjoint four-row blocks.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Code
open Finset Real Readout Block

variable {D T : Type} [Fintype D] [Fintype T] [Nonempty T]
    {b m h : ℕ} {M η a : ℝ}

abbrev Vec (m : ℕ) := EuclideanSpace ℝ (Fin m)
abbrev Table (D : Type) (m h b : ℕ) := (D → Fin (h+1)) → Fin m → Fin (2^b)

def bin (b : ℕ) (M a x : ℝ) : Fin (2^b) :=
  if h : ⌊(x+M)/a⌋₊ < 2^b then ⟨_,h⟩ else ⟨0,by positivity⟩

def unbin (M a : ℝ) (c : Fin (2^b)) := c.val*a-M

theorem rounded {x : ℝ} (hx : |x| ≤ M) (ha : 0 < a) (hb : 1+2*M/a ≤ (2:ℝ)^b) :
    |x-unbin M a (bin b M a x)| ≤ a := by
  have hh : 0 ≤ (x+M)/a := div_nonneg (by linarith [(abs_le.mp hx).1]) ha.le
  have hu : (x+M)/a < (2:ℝ)^b := by
    linarith [div_le_div_of_nonneg_right
      (show x+M ≤ 2*M by linarith [(abs_le.mp hx).2]) ha.le]
  have hf : ⌊(x+M)/a⌋₊ < 2^b := by exact_mod_cast (Nat.floor_le hh).trans_lt hu
  rw [bin,dite_eq_left hf,unbin]
  have h₁ := (le_div_iff₀ ha).mp (Nat.floor_le hh)
  have h₂ := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one ((x+M)/a))
  dsimp only
  rw [abs_le]
  constructor <;> linarith

def encode (k : T → D → ℝ) (v : T → Vec m) (h b : ℕ) (M a : ℝ) : Table D m h b :=
  fun ν i ↦ bin b M a (weighted (fun j ↦ mon (fun l ↦ (ν l).val) (k j)) v i)

def readTable (S : Table D m h b) (M a : ℝ) (ν : D → ℕ) : Vec m :=
  WithLp.toLp 2 fun i ↦ unbin M a
    (S (fun l ↦ ⟨min (ν l) h, Nat.lt_succ_of_le (min_le_right _ _)⟩) i)

theorem entry (k : T → D → ℝ) (v : T → Vec m) (hk : ∀ i l, |k i l| ≤ 1)
    (hv : ∀ i, ‖v i‖ ≤ M) (ha : 0 < a) (hb : 1+2*M/a ≤ (2:ℝ)^b)
    (ν : D → ℕ) (hν : ∑ i, ν i ≤ h) :
    ‖weighted (fun j ↦ mon ν (k j)) v - readTable (encode k v h b M a) M a ν‖ ≤
      √(m:ℝ) * a := by
  let y := weighted (fun j ↦ mon ν (k j)) v
  have hy : ‖y‖ ≤ M := by
    apply mean_le
    intro i
    have hp : |mon ν (k i)| ≤ 1 := by
      rw [mon,Finset.abs_prod]
      refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) ?_
      intro l _
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (hk i l)
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hp).trans (hv i)
  have hν' : (fun l ↦ min (ν l) h) = ν := funext fun l ↦
    min_eq_left ((single_le_sum (f:=ν) (fun _ _ ↦ Nat.zero_le _) (mem_univ l)).trans hν)
  have hc (i : Fin m) :
      ‖(y - readTable (encode k v h b M a) M a ν) i‖ ≤ a := by
    have hx : |y i| ≤ M := by simpa using (PiLp.norm_apply_le y i).trans hy
    simp only [PiLp.sub_apply,Real.norm_eq_abs,readTable,encode,hν']
    exact rounded hx ha hb
  change ‖y - _‖ ≤ _
  rw [EuclideanSpace.norm_eq]
  refine (sqrt_le_sqrt (sum_le_sum (s:=univ)
    (fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hc i) 2))).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sqrt_mul (by positivity),sqrt_sq ha.le]

theorem bits (D : Type) [Fintype D] [DecidableEq D] (m h b : ℕ) :
    Fintype.card (Table D m h b) = 2^(m*(h+1)^Fintype.card D*b) := by
  simp only [Table,Fintype.card_fun,Fintype.card_fin,← pow_mul]
  ring_nf

theorem store [DecidableEq D] {n : ℕ} (hn : m*(h+1)^Fintype.card D*b ≤ n) :
    Nonempty (Table D m h b ↪ (Fin n → Bool)) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  exact Nat.pow_le_pow_right (by decide) hn

/-- The cells containing (0,0) and (0,1) are siblings exactly in one order. -/
def sibling (split : Bool) (x y : Bool × Bool) : Bool :=
  if split then x.1 == y.1 else x.2 == y.2

def relation {n : ℕ} (order : Fin n → Bool) (i : Fin n) := sibling (order i)

theorem distinguish {n : ℕ} : Function.Injective (relation (n:=n)) := by
  intro f g h
  have get (x : Bool) : sibling x (false,false) (false,true) = x := by
    cases x <;> decide
  funext i
  rw [← get (f i),← get (g i)]
  exact congrFun (congrFun (congrFun h i) (false,false)) (false,true)

end CertifiedAttention.Code
