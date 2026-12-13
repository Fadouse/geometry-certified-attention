module

public import CertifiedAttention.Tariff

/-!
# Two resolutions on the actual midpoint grid

The coarse cube has o subdivisions per axis. After peeling s leading
digits off its first coordinate, each remainder coordinate is divided l
ways. A group (c,z) varies all the leading digits at a fixed sub-box z.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Boxes
open Finset Real Hidden Oracle Strips Resolution CertifiedAttention.Lattice

abbrev Group (d o l : ℕ) := Rows (d+1) o × Rows (d+1) l
abbrev Points (d s o l m : ℕ) := Group d o l × (Bits s × Rest d s m)

def joinRest (d s l m : ℕ) : Rows (d+1) l × Rest d s m ≃ Rest d s (l*m) :=
  (((Fin.consEquiv (fun _ : Fin (d+1) ↦ Fin l)).symm.prodCongr (Equiv.refl _)).trans
    (Equiv.prodProdProdComm _ _ _ _)).trans
    (finProdFinEquiv.prodCongr ((layer d l (2^s*m)).trans
      (Equiv.piCongrRight fun _ ↦ finCongr (Nat.mul_left_comm l (2^s) m))))

def unpack (d s o l m : ℕ) : Points d s o l m ≃ Point d s o (l*m) :=
  ((Equiv.prodProdProdComm _ _ _ _).trans (Equiv.prodAssoc _ _ _)).trans
    ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr (joinRest d s l m)))

def grid (d s o l m : ℕ) : Points d s o l m ≃ Full d s o (l*m) :=
  (unpack d s o l m).trans (enum d s o (l*m))

variable {d s o l m r : ℕ} {R M β L : ℝ}

theorem rest_zero (z : Rows (d+1) l) (y : Rest d s m) :
    (joinRest d s l m (z,y)).1 = finProdFinEquiv (z 0,y.1) := rfl

theorem rest_succ (z : Rows (d+1) l) (y : Rest d s m) (i : Fin d) :
    (joinRest d s l m (z,y)).2 i = finCongr (Nat.mul_left_comm l (2^s) m)
      (finProdFinEquiv (z i.succ, y.2 i)) := rfl

theorem rest_coord (z : Rows (d+1) l) (y : Rest d s m) (i : Fin (d+1)) :
    coord (joinRest d s l m (z,y)) i = mid (z i) + coord y i / l := by
  cases i using Fin.cases <;>
    simp only [coord,Fin.cons_zero,Fin.cons_succ,rest_zero,rest_succ,mid_cast,mid_pair]

theorem cube (p : Points d s o l m) :
    ((enum d s o (l*m)).symm (grid d s o l m p)).1 = p.1.1 := by
  rw [grid,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem annihilate (A R : ℝ) (w : Rest d s m → ℝ) (hr : r < s) :
    Vanish (grid d s o l m) (pattern A w) (key R) r :=
  vanish _ _ _ _ hr (fun c y ↦ Strips.affine R c.1 (joinRest d s l m (c.2,y)))

theorem height [NeZero m] (β A : ℝ) (w : Rest d s m → ℝ) :
    Signal (grid d s o l m) (pattern A w) (score β)
      (A * tilted (residual (β/↑(o*l))) w * response s (β/o)) := by
  refine signal _ _ _ _ (fun c ↦ β*(mid (c.1 0) + mid (c.2 0)/2^s/o)) _
    (fun i ↦ β/o * place i) ?_
  intro c b y
  change β * mid (enum d s o (l*m) (c.1,b,joinRest d s l m (c.2,y)) 0) = _
  rw [coord0,rest_zero,mid_pair,scale_field,Strips.residual,Nat.cast_mul]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem bounded_height (hb : 0 < β) (hm : 0 < M) (d s t k m : ℕ) [NeZero m] :
    ∃ H, Signal (grid d s (2^t) (2^k) m) (pattern M (fun _ ↦ 1)) (score β) H ∧
      M * coefficient s β * scale t ^ s ≤ H := by
  refine ⟨_,height β M _,?_⟩
  have hz : 0 < ∑ y : Rest d s m, exp (residual (β / ↑((2:ℕ)^t*2^k)) y) :=
    sum_pos (fun _ _ ↦ exp_pos _) univ_nonempty
  simp only [tilted,mul_one,div_self hz.ne',mul_assoc M]
  exact mul_le_mul_of_nonneg_left (response_lower hb s t) hm.le

theorem smooth_height (hb : 0 < β) (hm : 0 < M) (hl : 0 < L) (hr : 0 < R) (d s t k m : ℕ)
    [NeZero m] :
    ∃ H, Signal (grid d s (2^t) (2^k) m)
      (pattern (smoothAmp d s (2^t*2^k) M L R) mask) (score β) H ∧
      smoothConst d s M L R β * scale t ^ s * scale (t+k) ≤ H := by
  refine ⟨_,height β _ _,?_⟩
  rw [← pow_add]
  have hw : attenuation d β ≤ tilted (residual (β / ↑((2:ℕ)^(t+k)))) (mask (d:=d) (s:=s) (m:=m)) :=
    tilted_lower _ _ (residual_bound hb (t+k)) mask_nonneg (by positivity) sum_mask
  have hh := mul_le_mul (amp_lower (d:=d) (s:=s) (t+k) hm.le hl.le hr.le) hw
    (attenuation_pos _ _).le (smooth_nonneg hm.le hl.le hr.le)
  have ht := scale_pos t
  have hc := coefficient_pos s hb
  refine le_trans (le_of_eq ?_) (mul_le_mul hh (response_lower hb s t) (by positivity)
    (mul_nonneg (smooth_nonneg hm.le hl.le hr.le) ((attenuation_pos _ _).le.trans hw)))
  unfold smoothConst
  ring

end CertifiedAttention.Boxes
