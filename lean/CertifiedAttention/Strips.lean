module

public import CertifiedAttention.Window

/-!
# Hidden assignments on the actual d-dimensional lattice

We index dimensions by d+1 to distinguish the first coordinate. The layer
has o points per outer axis and 2^s m points per inner axis. Leading bits
of the first coordinate enumerate strips, independently of all remainders.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Strips
open Finset Real Hidden Oracle Window CertifiedAttention.Lattice

abbrev Rest (d s m : ℕ) := Fin m × Rows d (2^s*m)
abbrev Point (d s o m : ℕ) := Rows (d+1) o × (Bits s × Rest d s m)
abbrev Full (d s o m : ℕ) := Rows (d+1) (o*(2^s*m))

def inner (d s m : ℕ) : Bits s × Rest d s m ≃ Rows (d+1) (2^s*m) :=
  (Equiv.prodAssoc _ _ _).symm.trans
    ((((binary s).prodCongr (Equiv.refl (Fin m))).trans finProdFinEquiv).prodCongr
      (Equiv.refl _ ) |>.trans (Fin.consEquiv (fun _ ↦ Fin (2^s*m))))

def enum (d s o m : ℕ) : Point d s o m ≃ Full d s o m :=
  ((Equiv.refl _).prodCongr (inner d s m)).trans (layer (d+1) o (2^s*m))

variable {d s o m : ℕ}

theorem inner_zero (b : Bits s) (y : Rest d s m) :
    inner d s m (b,y) 0 = finProdFinEquiv (binary s b, y.1) := by
  simp [inner,Fin.consEquiv]

theorem inner_succ (b : Bits s) (y : Rest d s m) (i : Fin d) :
    inner d s m (b,y) i.succ = y.2 i := by simp [inner,Fin.consEquiv]

theorem outer (c : Rows (d+1) o) (j : Bits s × Rest d s m) (i : Fin (d+1)) :
    (enum d s o m (c,j) i).val / (2^s*m) = (c i).val :=
  layer_div c (inner d s m j) i

theorem tree (hm : ∃ n : ℕ, m = 2^n) {P : Finset (Full d s o m)} (hp : Cyclic P) :
    Nested (enum d s o m) P := by
  obtain ⟨n,hn⟩ := hm
  exact nested _ outer ⟨s+n,by rw [hn,pow_add]⟩ hp

theorem coord0 (c : Rows (d+1) o) (b : Bits s) (y : Rest d s m) :
    mid (enum d s o m (c,b,y) 0) =
      mid (c 0) + (field place b + mid y.1 / 2^s) / o := by
  change mid (layer _ _ _ (c,inner d s m (b,y)) 0) = _
  rw [layer_apply, mid_pair, inner_zero, mid_pair, mid_binary, Nat.cast_pow, Nat.cast_ofNat]

theorem coordS (c : Rows (d+1) o) (b : Bits s) (y : Rest d s m) (i : Fin d) :
    mid (enum d s o m (c,b,y) i.succ) = mid (c i.succ) + mid (y.2 i) / o := by
  change mid (layer _ _ _ (c,inner d s m (b,y)) i.succ) = _
  rw [layer_apply, mid_pair, inner_succ]

theorem scale_field (a : ℝ) (b : Bits s) :
    field (fun i ↦ a * place i) b = a * field place b := by
  simp only [field, mul_sum, mul_assoc]

theorem affine (R : ℝ) (c : Rows (d+1) o) (y : Rest d s m) :
    Affine (fun b ↦ key R (enum d s o m (c,b,y))) := by
  intro i
  cases i using Fin.cases with
  | zero =>
    refine ⟨R*(mid (c 0)+mid y.1/2^s/o),fun i ↦ R/o * place i,fun b ↦ ?_⟩
    simp only [key, coord0, scale_field]; ring
  | succ i =>
    refine ⟨R*(mid (c i.succ)+mid (y.2 i)/o),fun _ ↦ 0,fun b ↦ ?_⟩
    simp [key, coordS, field]

def score {g : ℕ} (β : ℝ) (x : Rows (d+1) g) := β * mid (x 0)

theorem score_query {g : ℕ} (β : ℝ) {R : ℝ} (hR : 0 < R) (x : Rows (d+1) g) :
    ∑ i, (if i = 0 then β / R else 0) * key R x i = score β x := by
  simp [key, score]
  field_simp

def residual (u : ℝ) (y : Rest d s m) := u * (mid y.1 / 2^s)
def response (s : ℕ) (u : ℝ) := ∏ i : Fin s, tanh (u * place i)

def family (d s o m : ℕ) (A : ℝ) (w : Rest d s m → ℝ) :=
  pattern (C := Rows (d+1) o) (s := s) A w

theorem annihilation (A R : ℝ) (w : Rest d s m → ℝ) {r : ℕ} (hr : r < s) :
    Vanish (enum d s o m) (family d s o m A w) (key R) r :=
  vanish _ _ _ _ hr (affine R)

theorem height [NeZero m] (β A : ℝ) (w : Rest d s m → ℝ) :
    Signal (enum d s o m) (family d s o m A w) (score β)
      (A * tilted (residual (β/o)) w * response s (β/o)) := by
  refine signal _ _ _ _ (fun c ↦ β * mid (c 0)) _ (fun i ↦ β/o * place i) ?_
  intro c b y
  rw [score, coord0, scale_field, residual]
  ring

def coord (y : Rest d s m) : Fin (d+1) → ℝ :=
  Fin.cons (mid y.1) (fun i ↦ mid (y.2 i))

theorem inside (y : Rest d s m) (i : Fin (d+1)) : |coord y i| ≤ 1 := by
  cases i using Fin.cases <;> simp [coord, mid_le]

def mask (y : Rest d s m) := profile (coord y)

theorem mask_nonneg (y : Rest d s m) : 0 ≤ mask y := profile_nonneg (inside y)
theorem mask_le (y : Rest d s m) : |mask y| ≤ 1 := profile_cap _

theorem sum_mask [NeZero m] :
    (Fintype.card (Rest d s m):ℝ) * (2/π)^(d+1) ≤ ∑ y : Rest d s m, mask y := by
  let n := 2^s*m
  have h (y : Rest d s m) : mask y = wave (mid y.1) * ∏ i, wave (mid (y.2 i)) := by
    simp [mask, profile, Fin.prod_univ_succ, coord]
  have he : ∑ z : Rows d n, ∏ i, wave (mid (z i)) =
      (∑ i : Fin n, wave (mid i))^d := by
    rw [← Fintype.prod_sum (fun _ : Fin d ↦ fun i : Fin n ↦ wave (mid i))]
    simp
  have hc : Fintype.card (Rest d s m) = m * n^d := by
    simp [Rest,Rows,n]
  rw [hc, Fintype.sum_prod_type]
  simp only [h, ← mul_sum, ← sum_mul]
  change _ ≤ (∑ i : Fin m, wave (mid i)) * ∑ z : Rows d n, ∏ i, wave (mid (z i))
  rw [he]
  have hn : NeZero n := ⟨by unfold n; exact Nat.mul_ne_zero (by positivity) (NeZero.ne _)⟩
  refine le_trans (le_of_eq ?_) (mul_le_mul (sum_lower m)
    (pow_le_pow_left₀ (by positivity) (sum_lower n) d) (by positivity)
    (sum_nonneg fun i _ ↦ wave_nonneg (mid_le i)))
  rw [Nat.cast_mul,Nat.cast_pow,pow_succ,mul_pow]
  ring

end CertifiedAttention.Strips
