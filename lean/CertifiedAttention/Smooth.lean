module

public import CertifiedAttention.Strips

/-!
# Global Euclidean Lipschitz control for every sign assignment

A strip label records the outer cube and the active bits. Its inverse side
scales are (2^s,1,…,1). Cauchy–Schwarz gives the factor √(4^s+d) in d+1
dimensions, including when two rows are in different strips.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Strips
open Finset Real Hidden Oracle Window CertifiedAttention.Lattice

variable {d s o m : ℕ}

def distance {I : Type*} [Fintype I] (x y : I → ℝ) := √(∑ i, (x i - y i)^2)

def tags (p : Point d s o m) : Fin (d+1) → ℕ :=
  Fin.cons (finProdFinEquiv (p.1 0,binary s p.2.1)).val (fun i ↦ (p.1 i.succ).val)

def freq (d s : ℕ) : Fin (d+1) → ℝ := Fin.cons ((2:ℝ)^s) (fun _ ↦ 1)

def sign (ω : Rows (d+1) o → Bool) (p : Point d s o m) :=
  digit (ω p.1) * parity p.2.1

theorem sign_abs (ω : Rows (d+1) o → Bool) (p : Point d s o m) :
    |sign ω p| = 1 := by simp [sign, abs_mul, digit_abs, parity_abs]

theorem sign_fixed (ω : Rows (d+1) o → Bool) (p q : Point d s o m)
    (h : tags p = tags q) : sign ω p = sign ω q := by
  have h0 := congrFun h 0
  simp only [tags, Fin.cons_zero] at h0
  have hh := finProdFinEquiv.injective (Fin.ext h0)
  have hc : p.1 = q.1 := by
    funext i
    cases i using Fin.cases with
    | zero => exact congrArg Prod.fst hh
    | succ j =>
      apply Fin.ext
      simpa [tags] using congrFun h j.succ
  have hb : p.2.1 = q.2.1 := (binary s).injective (congrArg Prod.snd hh)
  rw [sign, sign, hc, hb]

theorem freq_norm : ∑ i, freq d s i ^ 2 = (4:ℝ)^s + d := by
  simp [freq, Fin.sum_univ_succ]
  rw [← pow_mul, Nat.mul_comm s 2, pow_mul (2:ℝ) 2 s]
  norm_num

theorem coordinate [NeZero o] (p : Point d s o m) (i : Fin (d+1)) :
    2 * (tags p i : ℝ) + coord p.2.2 i =
    freq d s i * ((o:ℝ) * (mid (enum d s o m p i) + 1)) - 1 := by
  have ho : 0 < (o:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne o)
  rcases p with ⟨c,b,y⟩
  cases i using Fin.cases with
  | zero =>
    simp only [tags, coord, freq, Fin.cons_zero, finProdFinEquiv_apply_val, coord0,
      ← mid_binary, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    simp only [mid, Grid.coord]
    push_cast
    field_simp
    ring
  | succ j =>
    simp only [tags, coord, freq, Fin.cons_succ, coordS]
    simp only [mid, Grid.coord]
    field_simp
    ring

theorem scaled_gap [NeZero o] {R : ℝ} (hR : 0 < R) (p q : Point d s o m) (i : Fin (d+1)) :
    gap (tags p) (tags q) (coord p.2.2) (coord q.2.2) i =
      o/R * (freq d s i * |key R (enum d s o m p) i - key R (enum d s o m q) i|) := by
  have hf : 0 ≤ freq d s i := by cases i using Fin.cases <;> simp [freq]
  rw [gap, coordinate, coordinate]
  rw [show (o:ℝ)/R * (freq d s i * |key R (enum d s o m p) i - key R (enum d s o m q) i|) =
      |o/R * (freq d s i * (key R (enum d s o m p) i - key R (enum d s o m q) i))| by
        rw [abs_mul,abs_mul,abs_of_nonneg hf,abs_of_nonneg (by positivity : 0 ≤ (o:ℝ)/R)]]
  congr 1
  unfold key
  field_simp
  ring

theorem euclidean [NeZero o] {R : ℝ} (hR : 0 < R) (p q : Point d s o m) :
    ∑ i, gap (tags p) (tags q) (coord p.2.2) (coord q.2.2) i ≤
      (o:ℝ)/R * (√((4:ℝ)^s+d) * distance (key R (enum d s o m p)) (key R (enum d s o m q))) := by
  simp only [scaled_gap hR, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let δ := fun i ↦ key R (enum d s o m p) i - key R (enum d s o m q) i
  have h := sqrt_le_sqrt (sum_mul_sq_le_sq_mul_sq univ (freq d s) (fun i ↦ |δ i|))
  rw [sqrt_sq_eq_abs, sqrt_mul (by positivity), freq_norm] at h
  simp only [sq_abs] at h
  exact (le_abs_self _).trans h

def smoothAmp (d s o : ℕ) (M L R : ℝ) :=
  min M (2*L*(R/o)/(π*√((4:ℝ)^s+d)))

theorem smooth_nonneg {M L R : ℝ} (hm : 0 ≤ M) (hl : 0 ≤ L) (hr : 0 ≤ R) :
    0 ≤ smoothAmp d s o M L R := le_min hm (by positivity)

def values (A : ℝ) (w : Rest d s m → ℝ) (ω : Rows (d+1) o → Bool) :=
  assign (enum d s o m) (family d s o m A w) ω

theorem value_bound {A M : ℝ} (ha : 0 ≤ A) (ham : A ≤ M) (w : Rest d s m → ℝ)
    (hw : ∀ y, |w y| ≤ 1) (ω : Rows (d+1) o → Bool) (x : Full d s o m) :
    |values A w ω x| ≤ M := by
  obtain ⟨⟨c,b,y⟩,rfl⟩ := (enum d s o m).surjective x
  rw [values, assigned, family, pattern, abs_mul, digit_abs, one_mul, abs_mul, parity_abs,
    mul_one, abs_mul, abs_of_nonneg ha]
  exact (mul_le_of_le_one_right ha (hw _)).trans ham

theorem smooth_value (A : ℝ) (ω : Rows (d+1) o → Bool) (p : Point d s o m) :
    values A mask ω (enum d s o m p) = A * (sign ω p * profile (coord p.2.2)) := by
  rcases p with ⟨c,b,y⟩
  rw [values, assigned, family, pattern, sign, mask]
  ring

theorem lipschitz [NeZero o] {M L R : ℝ} (hm : 0 ≤ M) (hl : 0 ≤ L) (hr : 0 < R)
    (ω : Rows (d+1) o → Bool) (x y : Full d s o m) :
    let v := values (smoothAmp d s o M L R) mask ω
    |v x - v y| ≤ L * distance (key R x) (key R y) := by
  have ho : 0 < (o:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne o)
  obtain ⟨p,rfl⟩ := (enum d s o m).surjective x
  obtain ⟨q,rfl⟩ := (enum d s o m).surjective y
  dsimp only
  rw [smooth_value, smooth_value, ← mul_sub, abs_mul, abs_of_nonneg (smooth_nonneg hm hl hr.le)]
  have hs := signed_diff _ _ (tags p) (tags q) _ _ (inside p.2.2) (inside q.2.2)
    (sign_abs ω p) (sign_abs ω q) (sign_fixed ω p q)
  have hh := hs.trans (mul_le_mul_of_nonneg_left (euclidean hr p q) (by positivity))
  refine (mul_le_mul (min_le_right _ _) hh (abs_nonneg _) (by positivity)).trans_eq ?_
  have hf : 0 < √((4:ℝ)^s+d) := by positivity
  field_simp

end CertifiedAttention.Strips
