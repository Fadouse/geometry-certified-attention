module

public import CertifiedAttention.Parity
public import CertifiedAttention.Grid

/-!
# Midpoint lattice, binary digits and cyclic splits

The outer grid and local point are related to the original row by a
bijection. Cyclic bisection boxes have adjacent dyadic side lengths.
Such a box is a union of complete cells or is contained in a single cell.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Lattice
open Finset Real Hidden Oracle Grid

abbrev Rows (d g : ℕ) := Fin d → Fin g

variable {o m d g s : ℕ}

def mid (i : Fin g) : ℝ := coord i / g
def key (R : ℝ) (i : Rows d g) (j : Fin d) := R * mid (i j)
def place (i : Fin s) : ℝ := ((2:ℝ)^(i.val+1))⁻¹

theorem mid_le (i : Fin g) : |mid i| ≤ 1 := by
  have hi : (i.val:ℝ)+1 ≤ g := by exact_mod_cast i.isLt
  have hg : (0:ℝ) < g := by linarith [Nat.cast_nonneg (α := ℝ) i.val]
  rw [mid, coord, abs_div, abs_of_pos hg, div_le_iff₀ hg, abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i.val]

theorem midpoint (R : ℝ) (i : Fin g) :
    R * mid i = -R + (2*i.val + 1 : ℝ) * R / g := by
  have h : (0:ℝ) < g := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
  rw [mid, coord]; field_simp; ring

theorem mid_pair (i : Fin o) (j : Fin m) :
    mid (finProdFinEquiv (i,j)) = mid i + mid j / o := by
  have ho : (0:ℝ) < o := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
  have hm : (0:ℝ) < m := by exact_mod_cast (Nat.zero_le j.val).trans_lt j.isLt
  simp only [mid, coord, finProdFinEquiv_apply_val, Nat.cast_add, Nat.cast_mul]
  field_simp
  ring

def binary : (s : ℕ) → Bits s ≃ Fin (2^s)
  | 0 => (Equiv.ofUnique _ (Fin 1)).trans (finCongr (pow_zero 2).symm)
  | s+1 =>
    ((Fin.consEquiv (fun _ : Fin (s+1) ↦ Bool)).symm.trans
      (finTwoEquiv.symm.prodCongr (binary s))).trans
        (finProdFinEquiv.trans (finCongr (pow_succ' 2 s).symm))

theorem mid_bit (b : Bool) : mid (finTwoEquiv.symm b) = digit b / 2 := by
  cases b <;> norm_num [mid,coord,finTwoEquiv,digit]

theorem mid_cast {n m : ℕ} (h : n = m) (i : Fin n) :
    mid (finCongr h i) = mid i := by subst m; rfl

theorem mid_binary (b : Bits s) : mid (binary s b) = field place b := by
  induction s with
  | zero =>
    have h : (binary 0 b).val = 0 := by have := (binary 0 b).isLt; simp at this; omega
    rw [mid, coord, h]
    simp [field]
  | succ s ih =>
    rw [binary]
    simp only [Equiv.trans_apply, Fin.consEquiv_symm_apply, Equiv.prodCongr_apply, Prod.map_apply, mid_cast,
      mid_pair, mid_bit, Nat.cast_ofNat, ih, field]
    rw [Fin.sum_univ_succ (n := s) (f := fun j ↦ place j * digit (b j)), sum_div]
    congr 1
    · simp [place]; ring
    · exact sum_congr rfl fun i _ ↦ by
        simp only [place, Fin.val_succ, Fin.tail, pow_succ]
        ring

def layer (d o m : ℕ) : Rows d o × Rows d m ≃ Rows d (o*m) :=
  (Equiv.arrowProdEquivProdArrow (Fin d) (fun _ ↦ Fin o) (fun _ ↦ Fin m)).symm.trans
    (Equiv.piCongrRight fun _ ↦ finProdFinEquiv)

theorem layer_apply (c : Rows d o) (y : Rows d m) (i : Fin d) :
    layer d o m (c,y) i = finProdFinEquiv (c i,y i) := rfl

theorem layer_div (c : Rows d o) (y : Rows d m) (i : Fin d) :
    (layer d o m (c,y) i).val / m = (c i).val := by
  rw [layer_apply, finProdFinEquiv_apply_val, Nat.add_mul_div_left _ _
    ((Nat.zero_le _).trans_lt (y i).isLt), Nat.div_eq_of_lt (y i).isLt, zero_add]

/-- Arbitrary aligned boxes with side counts 2^a or 2^(a+1). -/
def Cyclic (P : Finset (Rows d g)) : Prop :=
  ∃ (a : ℕ) (width label : Fin d → ℕ), (∀ i, width i = 2^a ∨ width i = 2^(a+1)) ∧
  ∀ x, x ∈ P ↔ ∀ i, (x i).val / width i = label i

theorem raw_cyclic (x : Rows d g) : Cyclic {x} := by
  refine ⟨0,fun _ ↦ 1,fun i ↦ (x i).val,fun _ ↦ Or.inl rfl,?_⟩
  intro y
  simp only [mem_singleton, Nat.div_one, Fin.val_inj]
  exact funext_iff

theorem coarsen {a b x y : ℕ} (hab : a ∣ b) (h : x/a = y/a) : x/b = y/b := by
  obtain ⟨z,rfl⟩ := hab
  rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h]

theorem nested {J : Type*} (e : Rows d o × J ≃ Rows d (o*m))
    (he : ∀ c j i, (e (c,j) i).val / m = (c i).val)
    (hm : ∃ n : ℕ, m = 2^n) {P : Finset (Rows d (o*m))} (hp : Cyclic P) :
    Nested e P := by
  obtain ⟨n,hn⟩ := hm
  obtain ⟨a,w,z,hw,hz⟩ := hp
  rcases le_or_gt n a with h|h
  · left
    intro c j l hj
    apply (hz _).mpr
    intro i
    have hd : m ∣ w i := by
      rw [hn]
      rcases hw i with hi | hi <;> rw [hi] <;> exact pow_dvd_pow _ (by omega)
    exact (coarsen hd ((he c l i).trans (he c j i).symm)).trans ((hz _).mp hj i)
  by_cases hem : P.Nonempty
  · right
    obtain ⟨x,hx⟩ := hem
    refine ⟨(e.symm x).1,fun y hy ↦ ?_⟩
    funext i
    have hd : w i ∣ m := by
      rw [hn]
      rcases hw i with hi | hi <;> rw [hi] <;> exact pow_dvd_pow _ (by omega)
    have hh (t : Rows d (o*m)) : (t i).val / m = ((e.symm t).1 i).val := by
      simpa using he (e.symm t).1 (e.symm t).2 i
    apply Fin.ext
    rw [← hh, ← hh]
    exact coarsen hd (((hz y).mp hy i).trans ((hz x).mp hx i).symm)
  · exact Or.inl fun c j _ hj ↦ (hem ⟨_,hj⟩).elim

end CertifiedAttention.Lattice
