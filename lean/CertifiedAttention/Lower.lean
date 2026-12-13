module

public import CertifiedAttention.Critical
public import CertifiedAttention.Height
public import CertifiedAttention.Peak

/-!
# Adaptive lower bounds on actual midpoint grids (Theorem 6(ii))

The fixed query is axial at scale β. A probe can be any aligned cyclic
box, including any singleton. The value class may be arbitrary as long as
it contains the constant assignments and the indicated hard family.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Lower
open Finset Real Resolution Oracle Adaptive Strips CertifiedAttention.Lattice

variable {d r g p G : ℕ} {M L R β ε c : ℝ} {E Q : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def bounded (M : ℝ) (v : Rows (d+1) g → ℝ) := ∀ i, |v i| ≤ M

def smooth (M L R : ℝ) (v : Rows (d+1) g → ℝ) :=
  bounded M v ∧ ∀ i j, |v i - v j| ≤ L * distance (key R i) (key R j)

def answers (r : ℕ) (R : ℝ) (node : Q → Finset (Rows (d+1) g)) (v : Rows (d+1) g → ℝ)
    (q : Q) := read (key R) r (node q) v

def Accurate (R β ε : ℝ) (u : E) (node : Q → Finset (Rows (d+1) g))
    (alg : Strategy Q (Reply (Fin (d+1)) r) E) (v : Rows (d+1) g → ℝ) :=
  ‖dense (score β) v • u - run (answers r R node v) alg‖ ≤ ε

def constant (d s p : ℕ) (c β : ℝ) := Peak.ψ β/2 * fraction d s p c

theorem constant_pos (d s p : ℕ) {c β : ℝ} (hc : 0 < c) (hb : 0 < β) :
    0 < constant d s p c β := mul_pos (div_pos (Peak.pos hb) (by norm_num)) (fraction_pos _ _ _ hc)

theorem dense_const {T : Type*} [Fintype T] [Nonempty T] (s : T → ℝ) (a : ℝ) :
    dense s (fun _ ↦ a) = a := by
  have h : 0 < total s := sum_pos (fun _ _ ↦ exp_pos _) univ_nonempty
  rw [dense, ← sum_mul]
  exact mul_div_cancel_left₀ _ h.ne'

theorem nonzero [NeZero g] (u : E) (hu : ‖u‖ = 1) (he : ε < M)
    (node : Q → Finset (Rows (d+1) g)) (alg : Strategy Q (Reply (Fin (d+1)) r) E)
    (ha : Accurate R β ε u node alg (fun _ ↦ M))
    (hb : Accurate R β ε u node alg (fun _ ↦ -M)) :
    1 ≤ cost (answers r R node (fun _ ↦ M)) alg := by
  cases alg with
  | stop v =>
    simp only [Accurate, dense_const,run] at ha hb
    have h := two_worlds hu ha hb
    linarith [le_abs_self (M - -M)]
  | ask q next => simp [cost,queries]

def Class (d : ℕ) := (g : ℕ) → (Rows (d+1) g → ℝ) → Prop

def Hard (V : Class d) (r p : ℕ) (c R β : ℝ) :=
  ∀ (t m : ℕ) [NeZero m],
  ∃ (f : Rows (d+1) (2^t) → Hidden.Bits (r+1) × Rest d (r+1) m → ℝ) (H : ℝ),
    Vanish (enum d (r+1) (2^t) m) f (key R) r ∧
    Signal (enum d (r+1) (2^t) m) f (score β) H ∧ c * scale t ^ p ≤ H ∧
    ∀ ω, V _ (assign (enum d (r+1) (2^t) m) f ω)

theorem lower (V : Class d) (hc : 0 < c) (hp : p ≠ 0) (hb : 0 < β)
    (hconst : ∀ n, V n (fun _ ↦ M) ∧ V n (fun _ ↦ -M)) (hh : Hard V r p c R β)
    (hg : g = 2^G) (hε : 0 < ε) (he : ε < M) (he' : ε ≤ c/2)
    (u : E) (hu : ‖u‖ = 1) (node : Q → Finset (Rows (d+1) g)) (hn : ∀ q, Cyclic (node q))
    (alg : Strategy Q (Reply (Fin (d+1)) r) E)
    (ok : ∀ v, V g v → Accurate R β ε u node alg v) :
    ∃ v, V g v ∧ constant (d+1) (r+1) p c β * target (d+1) p (g^(d+1)) ε ≤
      (cost (answers r R node v) alg : ℝ) := by
  have h : let W := fraction (d+1) (r+1) p c * target (d+1) p (g^(d+1)) ε
           W ≤ 1 ∨ ∃ t : ℕ, r+1+t ≤ G ∧ 2*ε ≤ c * scale t^p ∧ W ≤ (2:ℝ)^(t*(d+1)) := by
    rw [hg]; exact critical _ _ _ G hp hc hε he'
  simp only [constant, mul_assoc]
  rcases h with h | ⟨t,ht,hc',hw⟩
  · have hi : NeZero g := ⟨by rw [hg]; positivity⟩
    refine ⟨fun _ ↦ M,(hconst g).1,?_⟩
    have hl := nonzero u hu he node alg (ok _ (hconst g).1) (ok _ (hconst g).2)
    have hψ := Peak.pos hb
    have hw : Peak.ψ β/2 ≤ 1 := by linarith [Peak.le_one hb]
    exact ((mul_le_of_le_one_right (by positivity) h).trans hw).trans (by exact_mod_cast hl)
  · let m := 2^(G-(r+1+t))
    have hi : NeZero m := ⟨by unfold m; positivity⟩
    have hsplit : g = 2^t * (2^(r+1)*m) := by
      unfold m
      rw [← pow_add, ← pow_add, show t+(r+1+(G-(r+1+t))) = G by omega, hg]
    clear hg
    subst g
    obtain ⟨f,H,hv,hs,hh',hadm⟩ := hh t m
    have hcost := tree_forced (enum d (r+1) (2^t) m) f (score β) (key R) r node hv
      (fun q ↦ tree ⟨_, rfl⟩ (hn q)) alg u hu hs (Peak.pos hb) (Peak.axial hb) hε (hc'.trans hh')
      (fun ω ↦ ok _ (hadm ω))
    refine ⟨_,hadm (plus _), le_trans ?_ hcost⟩
    have hψ := Peak.pos hb
    refine (mul_le_mul_of_nonneg_left hw (by positivity)).trans_eq ?_
    simp [Rows,pow_mul]
    ring

theorem bounded_hard (d r : ℕ) (R : ℝ) (hm : 0 < M) (hb : 0 < β) :
    Hard (d:=d) (fun _ ↦ bounded M) r (r+1) (M * coefficient (r+1) β) R β := by
  intro t m _
  obtain ⟨H,h,hl⟩ := bounded_height hb hm d (r+1) t m
  exact ⟨_,H,annihilation _ _ _ (Nat.lt_succ_self r),h,hl,
    fun ω ↦ value_bound hm.le le_rfl _ (by simp) ω⟩

theorem smooth_hard (d r : ℕ) (hm : 0 < M) (hl : 0 < L) (hr : 0 < R) (hb : 0 < β) :
    Hard (d:=d) (fun _ ↦ smooth M L R) r (r+2) (smoothConst d (r+1) M L R β) R β := by
  intro t m _
  obtain ⟨H,h,hs⟩ := smooth_height hb hm hl hr d (r+1) t m
  refine ⟨_,H,annihilation _ _ _ (Nat.lt_succ_self r), h,hs,fun ω ↦ ?_⟩
  exact ⟨value_bound (smooth_nonneg hm.le hl.le hr.le) (min_le_left _ _) _ mask_le ω,
    lipschitz hm.le hl.le hr ω⟩

/-- Constants and the small-tolerance threshold precede the grid size,
tolerance, available nodes and strategy in the quantifier order. -/
def Rate (V : Class d) (r p : ℕ) (R β : ℝ) (u : E) (Q : Type*) :=
  ∃ K ε₀ : ℝ, 0 < K ∧ 0 < ε₀ ∧
    ∀ (g G : ℕ), g = 2^G → ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∀ node : Q → Finset (Rows (d+1) g), (∀ q, Cyclic (node q)) →
    ∀ alg : Strategy Q (Reply (Fin (d+1)) r) E,
    (∀ v, V g v → Accurate R β ε u node alg v) →
    ∃ v, V g v ∧ K * target (d+1) p (g^(d+1)) ε ≤ (cost (answers r R node v) alg : ℝ)

theorem rate_of_hard (V : Class d) (hc : 0 < c) (hp : p ≠ 0) (hb : 0 < β)
    (hm : 0 < M) (hconst : ∀ n, V n (fun _ ↦ M) ∧ V n (fun _ ↦ -M))
    (hh : Hard V r p c R β) (u : E) (hu : ‖u‖ = 1) (Q : Type*) :
    Rate V r p R β u Q := by
  refine ⟨_,min M (c/2),constant_pos (d+1) (r+1) p hc hb,by positivity,?_⟩
  intro g G hg ε hε he node hn alg ok
  exact lower V hc hp hb hconst hh hg hε (lt_min_iff.mp he).1 (lt_min_iff.mp he).2.le
    u hu node hn alg ok

/-- Theorem 6(ii), bounded values. -/
theorem bounded_lower (d r : ℕ) (R : ℝ) (hm : 0 < M) (hb : 0 < β)
    (u : E) (hu : ‖u‖ = 1) (Q : Type*) :
    Rate (d:=d) (fun _ ↦ bounded M) r (r+1) R β u Q := by
  apply rate_of_hard _ (mul_pos hm (coefficient_pos (r+1) hb)) (by omega) hb hm _
    (bounded_hard d r R hm hb) u hu
  intro n
  simp [bounded,abs_of_pos hm]

/-- Theorem 6(ii), Lipschitz values. -/
theorem lipschitz_lower (d r : ℕ) (hm : 0 < M) (hl : 0 < L) (hr : 0 < R) (hb : 0 < β)
    (u : E) (hu : ‖u‖ = 1) (Q : Type*) :
    Rate (d:=d) (fun _ ↦ smooth M L R) r (r+2) R β u Q := by
  apply rate_of_hard _ (smoothConst_pos d (r+1) hm hl hr hb) (by omega) hb hm _
    (smooth_hard d r hm hl hr hb) u hu
  intro n
  have hh (x y : Rows (d+1) n) : 0 ≤ L * distance (key R x) (key R y) :=
    mul_nonneg hl.le (sqrt_nonneg _)
  simp [smooth,bounded,abs_of_pos hm,hh]

end CertifiedAttention.Lower
