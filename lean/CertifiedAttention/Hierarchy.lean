module

public import CertifiedAttention.Coding
public import CertifiedAttention.Ambient
public import CertifiedAttention.Quartet

/-!
# Public siblings on a labelled grid

Take the final sweep in the order 3,...,d,1,2. Before the last two
splits each block fixes all coordinates except the low bits on axes
one and two. Choosing which bit is tested first determines the parent
of every row. The decoder sees only equality of these parents.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Code
open Real Finset Quartet CertifiedAttention.Lattice

variable {d o z n m h b : ℕ} {M R β a ε : ℝ}

abbrev Tile (d o : ℕ) := Group d o 1
abbrev Label (d o : ℕ) := Full d o 1

theorem capacity (d o : ℕ) :
    Fintype.card (Tile d o) * 4 = (o*2)^(d+2) := by
  have ht := Fintype.card_congr (Quartet.enum d o 1)
  rw [Fintype.card_prod] at ht
  simpa [Quad, Hidden.Bits, Full, Rows, Fintype.card_fun, Tile] using ht

def corner (c : Tile d o) (x : Bool × Bool) : Label d o :=
  Quartet.enum d o 1 (c,![x.1,x.2],())

/-- The group specifies a 2 by 2 face. Its first two coordinates
are the two offsets within their respective pairs of adjacent rows. -/
theorem coords (c : Tile d o) (x : Bool × Bool) :
    (corner c x 0).val = 2*(c.1 0).val + (finTwoEquiv.symm x.1).val ∧
    (corner c x 1).val = 2*(c.1 1).val + (finTwoEquiv.symm x.2).val ∧
    ∀ i : Fin d, (corner c x i.succ.succ).val =
      2*(c.1 i.succ.succ).val + (c.2.2 i).val := by
  have offset (b : Bool) (v : Fin 1) :
      (finProdFinEquiv (finTwoEquiv.symm b,v)).val = (finTwoEquiv.symm b).val := by
    rw [finProdFinEquiv_apply_val]
    simp [Fin.val_eq_zero]
  simp [corner,as_layer,layer_apply,Quartet.inner,join,finProdFinEquiv_apply_val,
    offset,Nat.add_comm]

def parent (split : Tile d o → Bool) (i : Label d o) :=
  let t := (Quartet.enum d o 1).symm i
  (t.1,if split t.1 then t.2.1 0 else t.2.1 1)

def siblings (split : Tile d o → Bool) (i j : Label d o) : Bool :=
  decide (parent split i = parent split j)

theorem read_pair (f : Tile d o → Bool) (c : Tile d o) (x y : Bool × Bool) :
    siblings f (corner c x) (corner c y) = sibling (f c) x y := by
  have eqb (u v : Bool) : decide (u=v) = (u==v) := by cases u <;> cases v <;> decide
  cases e : f c <;> simp [siblings,corner,parent,sibling,e,eqb]

def scaled (R : ℝ) (q : Ambient.Query d z) (i : Fin d) :=
  R * Padding.restrict q i

theorem scale_bound (hr : 0 ≤ R) (q : Ambient.Query d z) (hq : R * ‖q‖ ≤ β) :
    oneNorm (scaled R q) ≤ √(d:ℝ) * β := by
  have hs : ∑ i, |Padding.restrict q i| ≤ √(d:ℝ) * ‖Padding.restrict q‖ := by
    rw [EuclideanSpace.norm_eq]
    simpa [Real.norm_eq_abs] using
      Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ : Fin d ↦ (1:ℝ))
        (fun i ↦ |Padding.restrict q i|)
  simp only [oneNorm,scaled,abs_mul,abs_of_nonneg hr,← mul_sum]
  refine (mul_le_mul_of_nonneg_left hs hr).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
    (Padding.restrict_le q) hr).trans hq) (sqrt_nonneg _)

theorem rescale (q : Ambient.Query d z) (v : Rows d o → Vec m) (R : ℝ) :
    Ambient.targetValue R q v =
      Tree.softmax (fun i ↦ Readout.affine (scaled R q) 0 (fun l ↦ mid (i l))) v := by
  rw [Ambient.target_proj,Game.targetValue]
  congr 1
  funext i
  rw [Function.comp_apply,Game.query]
  simp only [Readout.affine,RegularGrid.point,WithLp.ofLp_toLp,key,scaled]
  exact congrArg (0 + ·) (sum_congr rfl fun _ _ ↦ by ring)

/-- An arbitrary string fixes the split order only on a fixed subset of
2 by 2 blocks. The rest use the same order for every value array. -/
def layout (loc : Fin n ↪ Tile d o) (bits : Fin n → Bool) : Tile d o → Bool :=
  Function.extend loc bits (fun _ ↦ false)

def extract (loc : Fin n ↪ Tile d o) (s : Label d o → Label d o → Bool)
    (i : Fin n) (x y : Bool × Bool) := s (corner (loc i) x) (corner (loc i) y)

theorem extract_layout (loc : Fin n ↪ Tile d o) (bits : Fin n → Bool) :
    extract loc (siblings (layout loc bits)) = relation bits := by
  funext i x y
  rw [extract,read_pair,layout,loc.injective.extend_apply]
  rfl

def viaSiblings (d o z m n : ℕ) (M R β ε : ℝ) : Prop :=
    ∃ (loc : Fin n ↪ Tile d o) (encode : (Label d o → Vec m) → Fin n → Bool)
      (decode : (Label d o → Label d o → Bool) → Ambient.Query (d+2) z → Vec m),
      ∀ v, (∀ i, ‖v i‖ ≤ M) → ∀ q, R * ‖q‖ ≤ β →
        ‖Ambient.targetValue R q v - decode (siblings (layout loc (encode v))) q‖ ≤ ε

/-- Proposition 11 on actual grid labels, including any zero padding. -/
theorem grid [NeZero o] (z : ℕ) (hr : 0 ≤ R)
    (ha : 0 < a) (hb : 1+2*M/a ≤ (2:ℝ)^b)
    (ht : m*(h+1)^(d+2)*b ≤ n) (hn : n*4 ≤ (o*2)^(d+2))
    (he : let B := √((d+2:ℕ):ℝ)*β
          exp (2*B) * (√(m:ℝ)*a + M*B^(h+1)/(h+1).factorial) ≤ ε) :
    viaSiblings d o z m n M R β ε := by
  rw [← capacity] at hn
  obtain ⟨loc⟩ : Nonempty (Fin n ↪ Tile d o) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; omega)
  let k (x : Label d o) (i : Fin (d+2)) := mid (x i)
  obtain ⟨bits,dec,hs⟩ := zero_reads (n:=n) (h:=h) (m:=m) (B:=√((d+2:ℕ):ℝ)*β)
    k (fun x i ↦ mid_le _) ha hb (by simpa only [Fintype.card_fin] using ht) he
  refine ⟨loc,bits,fun s q ↦ dec (extract loc s) (scaled R q),fun v hv q hq ↦ ?_⟩
  dsimp only
  rw [rescale,extract_layout]
  exact hs v hv _ (scale_bound hr q hq)

/-- The bit budget is a degree-(dimension + 1) product of rounded
linear functions of log(1/ε). The offset is independent of the grid,
ambient padding and tolerance. -/
theorem grid_rate (d : ℕ) (hm : 0 < m) (hM : 0 ≤ M) (hr : 0 ≤ R) (hβ : 0 ≤ β) :
    ∃ T : ℝ, 0 < T ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      let t := T + log ε⁻¹
      let n := m*(⌈4*t⌉₊+1)^(d+2)*⌈2*t/log 2⌉₊
      ∀ o z : ℕ, [NeZero o] → n*4 ≤ (o*2)^(d+2) →
        viaSiblings d o z m n M R β ε := by
  let B := √((d+2:ℕ):ℝ)*β
  let T := exp 1 + (2*B)^2 + 2*M*√(m:ℝ) + 2*M + 2*B + 2
  have hB : 0 ≤ B := by unfold B; positivity
  have ha : 0 ≤ 2*M*√(m:ℝ) := by positivity
  have hs : 0 ≤ (2*B)^2 := sq_nonneg _
  have hx := exp_pos 1
  refine ⟨T,by unfold T; positivity,fun ε hε h₁ ↦ ?_⟩
  let t := T + log ε⁻¹
  have hl : 0 ≤ log ε⁻¹ := by rw [log_inv]; exact neg_nonneg.mpr (log_nonpos hε.le h₁)
  have ht : exp 1 ≤ t := by unfold t T; linarith
  have ht' : 1 < t := (one_lt_exp_iff.mpr (by norm_num : (0:ℝ) < 1)).trans_le ht
  have hlog : 1 ≤ log t := (log_le_log hx ht).trans' (log_exp 1).symm.le
  have hsq : (2*B)^2 ≤ t := by unfold t T; linarith
  have hsize : 1+2*M*√(m:ℝ) ≤ exp t := by
    refine le_trans ?_ (add_one_le_exp t)
    unfold t T; linarith
  have hscale : M ≤ exp (t/2) := by
    refine le_trans ?_ (add_one_le_exp (t/2))
    unfold t T; linarith
  have he : 2 * exp (2*B-t) ≤ ε := by
    have htwo : 2 ≤ exp 2 := by linarith [add_one_le_exp 2]
    refine (mul_le_mul_of_nonneg_right htwo (exp_pos _).le).trans ?_
    rw [← exp_add, ← exp_log hε] -- keep ε in t folded
    apply exp_le_exp.mpr
    unfold t T
    rw [log_inv]
    linarith
  obtain ⟨hp,hbits,herr⟩ := precision hlog ht' hB hsq hm hM hsize hscale he
  intro _ _ o z _ hn
  exact grid z hr hp hbits le_rfl hn herr

end CertifiedAttention.Code
