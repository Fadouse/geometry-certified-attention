module

public import CertifiedAttention.Sandwich

/-!
# Finite-grid resolution thresholds after Corollary 7

There are o = g/a leaves per axis. The necessary condition applies to
the infimum risk. The sufficient condition gives an actual decoder.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.ProductGrid
open Real Oracle CertifiedAttention.Lattice

variable {d o a m : ℕ} {E Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β R M ε : ℝ}

theorem resolution_needed {z : ℝ} (ho : 0 < z) (he : 0 < ε) (hm : ε < M)
    (h : Quartet.lower (β/z) ≤ ε/M) :
    β / (2*√2 * artanh (√(ε/M))) ≤ z := by
  have hM := he.trans hm
  have hl : √(ε/M) < 1 := by
    have hlt := (div_lt_one hM).mpr hm
    simpa using Real.sqrt_lt_sqrt (by positivity) hlt
  have ha := artanh_pos (x:=√(ε/M)) ⟨by positivity,hl⟩
  have hh : tanh (β/z/(2*√2)) ≤ √(ε/M) :=
    (le_abs_self _).trans ((sqrt_sq_eq_abs _).symm.le.trans (sqrt_le_sqrt h))
  have ht := artanh_le_artanh (neg_one_lt_tanh _) hl hh
  rw [artanh_tanh, div_le_iff₀ (by positivity), div_le_iff₀ ho] at ht
  rw [div_le_iff₀ (by positivity)]
  exact ht.trans_eq (by ring)

theorem resolution_suffices {z : ℝ} (a : ℕ) (ho : 0 < z) (hb : 0 ≤ β)
    (hm : 0 < M) (he : 0 < ε) (h : β * √(M/(6*ε)) ≤ z) :
    M * upper a (β/z) ≤ ε := by
  have hsq := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow,sq_sqrt (by positivity), ← mul_div_assoc, div_le_iff₀ (by positivity)] at hsq
  have hu : upper a (β/z) ≤ (β/z)^2/6 := by
    have h₁ : upper a (β/z) ≤ exponent a (β/z) := by
      unfold upper
      linarith [add_one_le_exp (-(exponent a (β/z)))]
    refine h₁.trans (div_le_div_of_nonneg_right ?_ (by norm_num))
    exact mul_le_of_le_one_left (sq_nonneg _) (sub_le_self _ (by positivity))
  refine (mul_le_mul_of_nonneg_left hu hm.le).trans ?_
  rw [div_pow, ← mul_div_assoc,div_le_iff₀ (by norm_num), ← mul_div_assoc,
    div_le_iff₀ (by positivity)]
  linarith

theorem finest [NeZero o] [NeZero m] (hb : 0 < β) :
    let g := (o:ℝ) * (2*m)
    0 < tanh (β/(√2*g))^2 ∧
      tanh (β/(√2*g))^2 ≤ Quartet.lower (β/o) := by
  have ho : (0:ℝ) < o := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne o)
  have hm : (1:ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hm' : (0:ℝ) < m := by linarith
  dsimp only
  have hp : 0 < tanh (β/(√2*(o*(2*m:ℝ)))) := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_pos (sinh_pos_iff.mpr (by positivity)) (zero_lt_one.trans_le (one_le_cosh _))
  refine ⟨pow_pos hp _, pow_le_pow_left₀ hp.le ?_ 2⟩
  rw [← artanh_le_artanh_iff ⟨neg_one_lt_tanh _,tanh_lt_one _⟩
    ⟨neg_one_lt_tanh _,tanh_lt_one _⟩,artanh_tanh,artanh_tanh,div_div]
  apply div_le_div_of_nonneg_left hb.le (by positivity)
  have h := mul_le_mul_of_nonneg_left hm (show 0 ≤ (o:ℝ)*(2*√2) by positivity)
  linarith

open Quartet in
theorem finite_grid [NeZero o] [NeZero m] (hr : 0 < R) (he : 0 < ε) (hm : ε < M)
    (hb : 0 < β) (u : E) (hu : ‖u‖ = 1) (node : Q → Finset (Full d o m))
    (hn : ∀ q, Coarse (layer (d+2) o (2*m)) (node q))
    (id : Rows (d+2) o → Q) (hid : ∀ c, node (id c) = leaf (2*m) c) :
    let g := (o:ℝ)*(2*m)
    let guarantees := errors (o:=o) (a:=2*m) E R M β node
    let R₀ := sInf guarantees
    (R₀ ≤ ε → β/(2*√2*artanh (√(ε/M))) ≤ o) ∧
    (β * √(M/(6*ε)) ≤ o → ε ∈ guarantees) ∧
    0 < M * tanh (β/(√2*g))^2 ∧ M * tanh (β/(√2*g))^2 ≤ R₀ := by
  have ho : (0:ℝ) < o := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne o)
  have hM := he.trans hm
  have hl := (sandwich hr hM β u hu node hn id hid).1
  obtain ⟨hp,hf⟩ := finest (o:=o) (m:=m) hb
  refine ⟨fun h ↦ resolution_needed ho he hm
    (hl.trans (div_le_div_of_nonneg_right h hM.le)),?_,mul_pos hM hp,?_⟩
  · intro h q hq
    obtain ⟨dec,hd⟩ := achievable E R β hM.le node id hid q hq
    exact ⟨dec,fun v hv ↦ (hd v hv).trans (resolution_suffices _ ho hb.le hM he h)⟩
  · rw [mul_comm M, ← le_div_iff₀ hM]
    exact hf.trans hl

end CertifiedAttention.ProductGrid
