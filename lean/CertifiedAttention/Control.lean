module

public import CertifiedAttention.Ratio

/-!
# Taylor controls for the value sum and the partition function

The proposal is constant inside each cell. It uses just the count and
mean key. Neither its law nor the estimator takes the softmax weights.
-/
@[expose] public section
noncomputable section
namespace CertifiedAttention.Random
open Finset Real Block Taylor Attention Node

variable {I : Type} {J : I → Type} [Fintype I] [Nonempty I]
    [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : ∀ i, J i → ℝ) (v : ∀ i, J i → E)

def proposal (t : Sigma J) := exp (avg (s t.1)) / base s
def gap (r : ℕ) (x : ℝ) := exp x - poly r x
def tailValue (r : ℕ) (x : ℝ) (y a : E) :=
  gap r x • (y - a) + gap (r+1) x • a
def massTail (r : ℕ) (t : Sigma J) := gap (r+1) (dev (s t.1) t.2)
def valueTail (r : ℕ) (t : Sigma J) :=
  tailValue r (dev (s t.1) t.2) (v t.1 t.2) (mean (v t.1))
def massHead (r : ℕ) :=
  (base s)⁻¹ * total s (fun i ↦ Taylor.approx (r+1) (s i))
def valueHead (r : ℕ) :=
  (base s)⁻¹ • ∑ i, term s v (poly r) (fun i ↦ Taylor.approx (r+1) (s i)) i

theorem base_pos : 0 < base s :=
  sum_pos (fun _ _ ↦ offset_pos _) univ_nonempty

theorem normalized : ∑ t, proposal s t = 1 := by
  have h : ∑ t : Sigma J, exp (avg (s t.1)) = base s := by
    rw [Fintype.sum_sigma,base]
    refine sum_congr rfl fun i _ ↦ ?_
    change ∑ _ : J i, exp (avg (s i)) = offset (s i)
    rw [sum_const,card_univ,nsmul_eq_mul,offset]
  simp only [proposal,← sum_div,h,div_self (base_pos s).ne']

theorem nonnegative (t : Sigma J) : 0 ≤ proposal s t :=
  div_nonneg (exp_pos _).le (base_pos s).le

theorem true_floor : 1 ≤ mass s / base s := by
  rw [one_le_div (base_pos s)]
  refine sum_le_sum fun i _ ↦ ?_
  rw [← Block.mass]
  exact le_mul_of_one_le_right (offset_pos _).le (z_ge_one _)

omit [Fintype I] [Nonempty I] in
theorem local_mass (r : ℕ) (i : I) :
    ∑ j, exp (avg (s i)) * massTail s r ⟨i,j⟩ =
      (∑ j, exp (s i j)) - offset (s i) * Taylor.approx (r+1) (s i) := by
  simp only [Taylor.approx,offset_avg,mul_sum,massTail,gap,mul_sub,shift_exp,sum_sub_distrib]

omit [Fintype I] [Nonempty I] in
theorem local_value (r : ℕ) (i : I) :
    ∑ j, exp (avg (s i)) • valueTail s v r ⟨i,j⟩ =
      (∑ j, exp (s i j) • v i j) -
      term s v (poly r) (fun i ↦ Taylor.approx (r+1) (s i)) i := by
  rw [term,smul_add,Taylor.approx,smul_smul,offset_avg,mul_sum,sum_smul,response,weighted,
    offset_mean,smul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [valueTail,tailValue,gap,smul_add,smul_sub,smul_smul,sub_smul,shift_exp]
  abel

omit [Nonempty I] in
theorem mass_center (r : ℕ) :
    massHead s r + center (proposal s) (massTail s r) = mass s / base s := by
  simp only [center,proposal,smul_eq_mul,div_eq_inv_mul,mul_assoc,← mul_sum,
    Fintype.sum_sigma,local_mass,sum_sub_distrib,massHead,total,Attention.mass]
  ring

theorem value_center (r : ℕ) :
    valueHead s v r + center (proposal s) (valueTail s v r) =
      (mass s / base s) • dense s v := by
  simp only [center,proposal,div_eq_inv_mul,mul_smul,← smul_sum,
    Fintype.sum_sigma,local_value,sum_sub_distrib,valueHead,balance,Attention.numerator,smul_sub]
  abel

variable {M R θ : ℝ}

omit [Fintype I] [Nonempty I] in
theorem value_norm (r : ℕ) (hv : ∀ i j, ‖v i j‖ ≤ M)
    (hr : ∀ i j, ‖v i j - mean (v i)‖ ≤ R)
    (hs : ∀ i j, |dev (s i) j| ≤ θ) (t : Sigma J) :
    ‖valueTail s v r t‖ ≤ rem r θ * R + rem (r+1) θ * M := by
  rw [valueTail,tailValue]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul,Real.norm_eq_abs,gap]
  have hx := hs t.1 t.2
  exact add_le_add (mul_le_mul (Taylor.error r hx) (hr _ _) (norm_nonneg _)
    ((abs_nonneg _).trans (Taylor.error r hx)))
    (mul_le_mul (Taylor.error (r+1) hx) (mean_le _ (hv _)) (norm_nonneg _)
      ((abs_nonneg _).trans (Taylor.error (r+1) hx)))

def prediction (r : ℕ) {n : ℕ} (t : Fin n → Sigma J) :=
  ratio (valueHead s v r + sample (valueTail s v r) t) (massHead s r + sample (massTail s r) t)

def noise (r : ℕ) (M R θ : ℝ) :=
  2 * (rem r θ * R + rem (r+1) θ * M)^2 + 2 * M^2 * (rem (r+1) θ)^2

theorem mse_bound (r : ℕ) {n : ℕ} (hn : 0 < n) (hv : ∀ i j, ‖v i j‖ ≤ M)
    (hr : ∀ i j, ‖v i j - mean (v i)‖ ≤ R)
    (hs : ∀ i j, |dev (s i) j| ≤ θ) :
    (n:ℝ) * ∑ t : Fin n → Sigma J, law (proposal s) t *
      ‖dense s v - prediction s v r t‖^2 ≤ noise r M R θ := by
  apply ratio_mse _ (normalized s) (nonnegative s) hn _ _ _ _ _
    (dense_bound s v hv) (true_floor s) (value_center s v r) (mass_center s r)
    (value_norm s v r hv hr hs)
  intro t
  rw [massTail,gap,Real.norm_eq_abs]
  exact Taylor.error _ (hs _ _)

theorem noise_le (r : ℕ) (hm : 0 ≤ M) (hr : 0 ≤ R) (ht : 0 ≤ θ) :
    noise r M R θ ≤ (2 * Level.budget r M R θ)^2 := by
  have h := rem_nonneg r ht
  have hh := rem_nonneg (r+1) ht
  unfold noise Level.budget
  have h₁ : 0 ≤ rem r θ * R * (rem (r+1) θ * M) := by positivity
  nlinarith only [sq_nonneg (rem r θ * R),sq_nonneg (rem (r+1) θ * M),h₁]

theorem guarantee (r : ℕ) {n : ℕ} (hn : 0 < n) {ε δ : ℝ} (he : 0 < ε)
    (hv : ∀ i j, ‖v i j‖ ≤ M) (hr : ∀ i j, ‖v i j - mean (v i)‖ ≤ R)
    (hs : ∀ i j, |dev (s i) j| ≤ θ) (hb : noise r M R θ ≤ n * ε^2 * δ) :
    ∑ t : Fin n → Sigma J, law (proposal s) t *
      miss ε ‖dense s v - prediction s v r t‖ ≤ δ :=
  tail_of_mse _ hn he (nonnegative s) _ ((mse_bound s v r hn hv hr hs).trans hb)

end CertifiedAttention.Random
