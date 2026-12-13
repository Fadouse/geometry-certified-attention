module

public import CertifiedAttention.PriceRate

/-!
# Choosing a hierarchy after observing values

Each entry can have its own adaptive decision tree and its own collection
of cyclic boxes. Only one entry needs to succeed for each input, including
the charge constraint. The lower bound already holds for the axial query.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Menu
open Real Finset Hidden Oracle Adaptive Program Resolution Strips
open CertifiedAttention.Lattice

variable {m g d r p n : ℕ} {M L R β ε c : ℝ} {Q E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]

def success (V : (Rows (d+1) g → ℝ) → Prop) (r n : ℕ) (R β ε : ℝ)
    (u : E) (node : Fin m → Q → Finset (Rows (d+1) g))
    (D : Fin m → Strategy Q (Answer (Fin (d+1)) E r) E) :=
  ∀ v, V v → ∃ i, let o := oracle (key R) r (node i) (embed u v)
    cost o (D i) ≤ n ∧ ‖dense (score β) v • u - run o (D i)‖ ≤ ε

theorem at_least_one [NeZero g] (he : 0 < ε) (he' : 3*m*ε ≤ M)
    (V : (Rows (d+1) g → ℝ) → Prop) (hV : ∀ x, 0 ≤ x → x ≤ M → V (fun _ ↦ x))
    (u : E) (hu : ‖u‖ = 1) (node : Fin m → Q → Finset (Rows (d+1) g))
    (D : Fin m → Strategy Q (Answer (Fin (d+1)) E r) E) (ok : success V r n R β ε u node D) :
    1 ≤ n := by
  let z := fun j : Fin (m+1) ↦ 3*(j.val:ℝ)*ε
  have hz (j : Fin (m+1)) : z j ≤ M := by
    have h : (j.val:ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    unfold z
    nlinarith
  choose a ha using fun j ↦ ok _ (hV (z j) (by unfold z; positivity) (hz j))
  by_contra! h
  have run_const (j : Fin (m+1)) :
      ‖z j • u - run (oracle (key R) r (node (a j)) (fun _ ↦ 0)) (D (a j))‖ ≤ ε := by
    have hb := ha j
    dsimp only at hb
    rw [Lower.dense_const] at hb
    cases heq : D (a j) with
    | stop x => rw [heq] at hb; exact hb.2
    | ask q f =>
      have hh := hb.1
      rw [heq,cost,queries,List.length_cons] at hh
      omega
  obtain ⟨i,j,hij,h₁⟩ := Fintype.exists_ne_map_eq_of_card_lt a (by simp)
  have h₂ := run_const i
  rw [h₁] at h₂
  have hh := abs_le.mp (two_worlds hu h₂ (run_const j))
  unfold z at hh
  rcases lt_or_gt_of_ne hij with h'|h'
  · have : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h')
    nlinarith
  · have : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val from h')
    nlinarith

theorem level {t b : ℕ} [NeZero b] (hrest : ∃ i : ℕ, b=2^i)
    (V : Lower.Class d) (h : Lower.Hard V r p c R β)
    (hm : 0 < m) (he : 0 < ε) (hb : 0 < β) (ht : 8*m*ε ≤ c*scale t^p)
    (hsize : 4*m ≤ Peak.ψ β * (2:ℝ)^(t*(d+1)))
    (u : E) (hu : ‖u‖ = 1) (node : Fin m → Q → Finset (Full d (r+1) (2^t) b))
    (hc : ∀ i q, Cyclic (node i q))
    (D : Fin m → Strategy Q (Answer (Fin (d+1)) E r) E)
    (ok : success (V _) r n R β ε u node D) :
    Peak.ψ β * (2:ℝ)^(t*(d+1)) / 2 ≤ m*n := by
  let e := enum d (r+1) (2^t) b
  obtain ⟨f,H,hv,hs,hH,hadm⟩ := h t b
  let S := score (g:=2^t*(2^(r+1)*b)) (d:=d) β
  let o := fun i w ↦ oracle (key R) r (node i) (embed u (assign e f w))
  choose mark hmark using fun i ↦ locality e f (key R) r hv (node i)
    (fun q ↦ tree hrest (hc i q))
  have loc (i) : Local (o i) (mark i) := by
    intro q w v hw
    simp only [o,oracle,lift_read _ _ _ u hu]
    have heq := hmark i q w v hw
    change read _ _ _ _ = read _ _ _ _ at heq
    rw [heq]
  choose pick hsel using fun w ↦ ok _ (hadm w)
  have hψ := Peak.pos hb
  have hs' : 4*m ≤ Peak.ψ β * (Fintype.card (Rows (d+1) (2^t)):ℝ) := by
    simpa [Rows,← pow_mul] using hsize
  have hcap := cap e S hψ (Peak.axial hb)
  have hy := price _ (Oracle.normalized e S) (by positivity) hcap hm
    (one_div_le_one_div_of_le (by positivity) hs') he (ht.trans hH)
    o mark loc D pick u hu (fun w ↦ by
      have ha := hsel w
      rw [← respond e f _ hs]
      exact ha)
  refine le_trans (le_of_eq ?_) hy
  simp only [Rows,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,← pow_mul]
  field_simp

def coeff (d r p m : ℕ) (c β : ℝ) :=
  Peak.ψ β / (4*m) * fraction (d+1) (r+1) p (c/(4*m))

theorem coeff_pos (d r p : ℕ) (hm : 0 < m) (hc : 0 < c) (hb : 0 < β) :
    0 < coeff d r p m c β :=
  mul_pos (div_pos (Peak.pos hb) (by positivity)) (fraction_pos _ _ _ (by positivity))

theorem lower (G : ℕ) (V : Lower.Class d) (h : Lower.Hard V r p c R β)
    (hV : ∀ x, 0 ≤ x → x ≤ M → V (2^G) (fun _ ↦ x))
    (hm : 0 < m) (hc : 0 < c) (hp : p ≠ 0) (hb : 0 < β)
    (he : 0 < ε) (heM : 3*m*ε ≤ M) (hec : 8*m*ε ≤ c)
    (u : E) (hu : ‖u‖ = 1) (node : Fin m → Q → Finset (Rows (d+1) (2^G)))
    (hn : ∀ i q, Cyclic (node i q))
    (D : Fin m → Strategy Q (Answer (Fin (d+1)) E r) E)
    (ok : success (V _) r n R β ε u node D) :
    coeff d r p m c β * Resolution.target (d+1) p ((2^G)^(d+1)) ε ≤ n := by
  have hψ := Peak.pos hb
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : (0:ℝ) < m := by positivity
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast at_least_one he heM _ hV u hu node D ok
  have he' : ε ≤ c/(4*m)/2 := by
    rw [le_div_iff₀ (by norm_num),le_div_iff₀ (by positivity)]
    linarith
  rw [coeff,mul_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  rcases critical (d+1) (r+1) p G hp (by positivity) he he' with hsmall | ⟨t,ht,hH,hbig⟩
  · apply le_trans (mul_le_of_le_one_right hψ.le hsmall)
    nlinarith [Peak.le_one hb]
  · have hN := mul_le_mul_of_nonneg_left hbig hψ.le
    by_cases hs : 4*m ≤ Peak.ψ β * (2:ℝ)^(t*(d+1))
    · have hsig : 8*m*ε ≤ c*scale t^p := by
        rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hH
        linarith
      let b := 2^(G-(r+1+t))
      have hrest : NeZero b := ⟨by unfold b; positivity⟩
      have hh (g) (eq : g = 2^t*(2^(r+1)*b)) (q : Fin m → Q → Finset (Rows (d+1) g))
          (legal : ∀ i x, Cyclic (q i x)) (accept : success (V g) r n R β ε u q D) :
          Peak.ψ β * (2:ℝ)^(t*(d+1))/2 ≤ m*n := by
        subst g
        exact level ⟨_,rfl⟩ V h hm he hb hsig hs u hu q legal D accept
      have eq : 2^G = 2^t*(2^(r+1)*b) := by
        unfold b
        rw [← pow_add,← pow_add,show t+(r+1+(G-(r+1+t)))=G by omega]
      nlinarith [hh _ eq node hn ok]
    · nlinarith

end CertifiedAttention.Menu
