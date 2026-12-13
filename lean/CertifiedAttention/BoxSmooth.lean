module

public import CertifiedAttention.Boxes

/-!
# Lipschitz windows after subdividing the residual coordinates

Tags record the coarse cube, sign strip and sub-box. Scaling the tag
identity by l gives a single estimate for points on either side of any
number of faces.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Boxes
open Finset Real Hidden Oracle Strips Window CertifiedAttention.Lattice

variable {d s o l m : ℕ}

def label (p : Points d s o l m) (i : Fin (d+1)) :=
  tags (unpack d s o l m p) i * l + (p.1.2 i).val

def waveSign (w : Group d o l → Bool) (p : Points d s o l m) :=
  digit (w p.1) * parity p.2.1

theorem fixed (w : Group d o l → Bool) (p q : Points d s o l m)
    (h : label p = label q) : waveSign w p = waveSign w q := by
  have hq (i : Fin (d+1)) : label p i / l = tags (unpack d s o l m p) i := by
    have hl := (p.1.2 i).isLt
    rw [label,Nat.mul_comm,Nat.mul_add_div (by omega : 0 < l),Nat.div_eq_of_lt hl,add_zero]
  have hr (x : Points d s o l m) (i) : (x.1.2 i).val = label x i % l := by
    rw [label,Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt (x.1.2 i).isLt]
  have hz : p.1.2 = q.1.2 := funext fun i ↦ Fin.ext (by rw [hr p,hr q,h])
  have hh : tags (unpack d s o l m p) = tags (unpack d s o l m q) := by
    funext i
    have hl := (q.1.2 i).isLt
    rw [← hq,h,label,Nat.mul_comm,Nat.mul_add_div (by omega : 0 < l),Nat.div_eq_of_lt hl,add_zero]
  have e := sign_fixed (fun c ↦ w (c,p.1.2)) _ _ hh
  change digit (w (p.1.1,p.1.2)) * parity p.2.1 =
    digit (w (q.1.1,p.1.2)) * parity q.2.1 at e
  change digit (w (p.1.1,p.1.2)) * parity p.2.1 = digit (w (q.1.1,q.1.2)) * parity q.2.1
  rw [← hz]
  exact e

theorem coord_id [NeZero o] [NeZero l] (p : Points d s o l m) (i : Fin (d+1)) :
    2 * (label p i : ℝ) + coord p.2.2 i =
      freq d s i * ((↑(o*l):ℝ) * (mid (grid d s o l m p i) + 1)) - 1 := by
  have hc := Strips.coordinate (unpack d s o l m p) i
  change 2 * (tags (unpack d s o l m p) i:ℝ) +
    coord (joinRest d s l m (p.1.2,p.2.2)) i = freq d s i *
      ((o:ℝ) * (mid (grid d s o l m p i) + 1)) - 1 at hc
  rw [rest_coord,mid,Grid.coord] at hc
  have hl : (l:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne l
  rw [label,Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
  field_simp [hl] at hc
  linarith only [hc]

theorem scaled [NeZero o] [NeZero l] {R : ℝ} (hR : 0 < R) (p q : Points d s o l m)
    (i : Fin (d+1)) :
    gap (label p) (label q) (coord p.2.2) (coord q.2.2) i =
      ↑(o*l)/R * (freq d s i * |key R (grid d s o l m p) i - key R (grid d s o l m q) i|) := by
  have hf : 0 ≤ freq d s i := by cases i using Fin.cases <;> simp [freq]
  rw [gap,coord_id,coord_id]
  rw [show ↑(o*l)/R * (freq d s i * |key R (grid d s o l m p) i - key R (grid d s o l m q) i|) =
      |↑(o*l)/R * (freq d s i * (key R (grid d s o l m p) i - key R (grid d s o l m q) i))| by
        rw [abs_mul,abs_mul,abs_of_nonneg hf,abs_of_nonneg (by positivity : 0 ≤ (↑(o*l):ℝ)/R)]]
  congr 1
  unfold key
  field_simp
  ring

theorem metric [NeZero o] [NeZero l] {R : ℝ} (hR : 0 < R) (p q : Points d s o l m) :
    ∑ i, gap (label p) (label q) (coord p.2.2) (coord q.2.2) i ≤
      ↑(o*l)/R * (√((4:ℝ)^s+d) *
        distance (key R (grid d s o l m p)) (key R (grid d s o l m q))) := by
  simp only [scaled hR, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let δ := fun i ↦ key R (grid d s o l m p) i - key R (grid d s o l m q) i
  have h := sqrt_le_sqrt (sum_mul_sq_le_sq_mul_sq univ (freq d s) (fun i ↦ |δ i|))
  rw [sqrt_sq_eq_abs, sqrt_mul (by positivity), freq_norm] at h
  simp only [sq_abs] at h
  exact (le_abs_self _).trans h

theorem bound {A M : ℝ} (ha : 0 ≤ A) (ham : A ≤ M) (f : Rest d s m → ℝ)
    (hf : ∀ y, |f y| ≤ 1) (w : Group d o l → Bool) (x : Full d s o (l*m)) :
    |assign (grid d s o l m) (pattern A f) w x| ≤ M := by
  obtain ⟨⟨c,b,y⟩,rfl⟩ := (grid d s o l m).surjective x
  rw [assigned,pattern,abs_mul,digit_abs,one_mul,abs_mul,parity_abs,mul_one,abs_mul,abs_of_nonneg ha]
  exact (mul_le_of_le_one_right ha (hf _)).trans ham

theorem smooth_value (A : ℝ) (w : Group d o l → Bool) (p : Points d s o l m) :
    assign (grid d s o l m) (pattern A mask) w (grid d s o l m p) =
      A * (waveSign w p * profile (coord p.2.2)) := by
  rcases p with ⟨c,b,y⟩
  rw [assigned,pattern,waveSign,mask]
  ring

theorem lipschitz [NeZero o] [NeZero l] {M L R : ℝ} (hm : 0 ≤ M) (hl : 0 ≤ L) (hr : 0 < R)
    (w : Group d o l → Bool) (x y : Full d s o (l*m)) :
    let v := assign (grid d s o l m) (pattern (smoothAmp d s (o*l) M L R) mask) w
    |v x - v y| ≤ L * distance (key R x) (key R y) := by
  have ho : 0 < (↑(o*l):ℝ) := by exact_mod_cast Nat.mul_pos (NeZero.pos o) (NeZero.pos l)
  obtain ⟨p,rfl⟩ := (grid d s o l m).surjective x
  obtain ⟨q,rfl⟩ := (grid d s o l m).surjective y
  dsimp only
  rw [smooth_value,smooth_value,← mul_sub,abs_mul,abs_of_nonneg (smooth_nonneg hm hl hr.le)]
  have hs := signed_diff _ _ (label p) (label q) _ _ (inside p.2.2) (inside q.2.2)
    (by simp [waveSign,abs_mul,digit_abs,parity_abs])
    (by simp [waveSign,abs_mul,digit_abs,parity_abs]) (fixed w p q)
  have hh := hs.trans (mul_le_mul_of_nonneg_left (metric hr p q) (by positivity))
  refine (mul_le_mul (min_le_right _ _) hh (abs_nonneg _) (by positivity)).trans_eq ?_
  have hf : 0 < √((4:ℝ)^s+d) := by positivity
  field_simp

end CertifiedAttention.Boxes
