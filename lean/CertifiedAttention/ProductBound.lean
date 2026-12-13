module

public import CertifiedAttention.SinhRatio
public import CertifiedAttention.SymmetricRisk
public import CertifiedAttention.Lattice

/-!
# A zero-raw-read decoder on equal product leaves (Corollary 7)

Only the value and key–value columns of each leaf enter the decoder.
The key geometry, query and masses are public. The score bound allows a
component of the query normal to the lattice.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.ProductGrid
open Finset Real Node Block CertifiedAttention.Lattice

def exponent (a : ℕ) (u : ℝ) := (1 - 1/(a:ℝ)^2)*u^2/6
def upper (a : ℕ) (u : ℝ) := 1 - exp (-(exponent a u))

variable {a d o : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (R : ℝ) (q : Fin d → ℝ)

def partition (d o a : ℕ) [NeZero o] [NeZero a] : Tree.Layer (Rows d (o*a)) where
  I := Rows d o
  J := fun _ ↦ Rows d a
  cells := inferInstance
  rows := fun _ ↦ inferInstance
  inhabited := inferInstance
  positive := fun _ ↦ inferInstance
  enum := (Equiv.sigmaEquivProd (Rows d o) (Rows d a)).trans (layer d o a)

def keys (c : Rows d o) (y : Rows d a) := key R (layer d o a (c,y))
def logits (c : Rows d o) (y : Rows d a) := Symmetric.score (keys R c) q y
def weights (o a : ℕ) (i : Fin d) := R / ((o:ℝ)*a) * q i

theorem split (c : Rows d o) (y : Rows d a) :
    logits R q c y = Symmetric.score (key R) q c + Grid.score (weights R q o a) y := by
  rw [logits, Symmetric.score, Symmetric.score, Grid.score, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [keys,key,key,layer_apply,mid_pair,weights]
  simp only [mid, div_eq_mul_inv, mul_inv_rev]
  ring

variable [NeZero a] [NeZero o]

omit [NeZero o] in
theorem centered (c : Rows d o) (y : Rows d a) :
    dev (logits R q c) y = Grid.score (weights R q o a) y := by
  have h : logits R q (a:=a) c = fun y ↦
      Symmetric.score (key R) q c + Grid.score (weights R q o a) y := funext (split R q c)
  rw [dev, h, avg_add, avg_const, Grid.centered]
  ring

def zeta (o a : ℕ) := avg (boltz (Grid.score (a:=a) (weights R q o a)))

omit [NeZero o] in
theorem identical (c : Rows d o) : z (J:=Rows d a) (logits R q c) = zeta R q o a := by
  simp only [z, centered, zeta]
  rfl

theorem proxy {β : ℝ} (hb : R^2 * (∑ j, q j^2) ≤ β^2) :
    log (zeta R q o a) ≤ exponent a (β/o) := by
  have ha : 1 ≤ (a:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne a)
  have ha' : 0 < (a:ℝ) := by linarith
  have ho : 0 < (o:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne o)
  have hh := Grid.product_subgaussian a (weights R q o a)
  refine hh.trans ?_
  rw [rms_sq, Grid.score_variance]
  simp only [weights, mul_pow, ← mul_sum, div_pow]
  have hc : 0 ≤ ((a:ℝ)^2 - 1) / (6*((o:ℝ)*a)^2) := by
    exact div_nonneg (by nlinarith) (by positivity)
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hb hc).trans_eq ?_)
  · field_simp
    ring
  · unfold exponent
    field_simp

def observations (v : Rows d (o*a) → E) (c : Rows d o) :=
  Recovery.observe (Symmetric.features (keys (a:=a) R c))
    (fun y ↦ v (layer d o a (c,y)))

def coeff (c : Rows d o) (a : ℕ) (j : Option (Fin d)) :=
  j.elim (1 - avg (logits R q (a:=a) c)) q

def decode (a : ℕ) (m : Rows d o → Option (Fin d) → E) : E :=
  (Attention.total (logits R q) (fun _ : Rows d o ↦ zeta R q o a) (J:=fun _ ↦ Rows d a))⁻¹ •
    ∑ c, exp (avg (logits R q (a:=a) c)) • Recovery.output (coeff R q c a) (m c)

omit [NeZero o] in
theorem exact_first (v : Rows d (o*a) → E) :
    decode R q a (observations (o:=o) (a:=a) R v) =
      Attention.first (logits R q) (fun c y ↦ v (layer d o a (c,y))) (fun _ ↦ zeta R q o a) := by
  rw [decode, Attention.first]
  congr 1
  refine sum_congr rfl fun c _ ↦ ?_
  rw [observations, Recovery.predict, ← affine_response, weighted, offset_mean]
  congr 1
  refine sum_congr rfl fun y _ ↦ ?_
  have h : Recovery.fit (Symmetric.features (keys (a:=a) R c)) (coeff R q c a) y =
      linear (dev (logits R q c) y) := by
    simp [Recovery.fit,Fintype.sum_option,Symmetric.features,coeff,linear,dev,logits,Symmetric.score]
    ring
  rw [h]

theorem zero_read {β M : ℝ} (hm : 0 ≤ M)
    (hb : R^2 * (∑ j, q j^2) ≤ β^2)
    (v : Rows d (o*a) → E) (hv : ∀ x, ‖v x‖ ≤ M) :
    ‖Tree.softmax (Symmetric.score (key R) q) v -
        decode R q a (observations (o:=o) (a:=a) R v)‖ ≤ M * upper a (β/o) := by
  rw [Tree.regroup (partition d o a), exact_first]
  have h := Attention.first_bound (J:=fun _ : Rows d o ↦ Rows d a)
    (logits R q) (fun c y ↦ v (layer d o a (c,y))) (fun _ _ ↦ hv _)
    (fun c ↦ (identical (a:=a) R q c).le)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hm)
  let A := Attention.base (J:=fun _ : Rows d o ↦ Rows d a) (logits R q)
  have hA : 0 < A := sum_pos (fun c _ ↦ offset_pos _) univ_nonempty
  have hz : 0 < zeta R q o a := boltz_pos _
  rw [upper, Attention.total, ← sum_mul]
  apply sub_le_sub_left
  change exp _ ≤ A/(A*zeta R q o a)
  rw [← div_div, div_self hA.ne', one_div, ← Real.exp_log hz, ← exp_neg]
  exact exp_le_exp.mpr (neg_le_neg (proxy R q hb))

end CertifiedAttention.ProductGrid
