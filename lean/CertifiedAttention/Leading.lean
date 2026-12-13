module

public import CertifiedAttention.RawReads

/-! # The common quadratic coefficient of the two resolution bounds -/
@[expose] public section
noncomputable section
namespace CertifiedAttention.ProductGrid
open Filter Topology Real

theorem lower_leading :
    Tendsto (fun u : ℝ ↦ Quartet.lower u / u^2) (𝓝[≠] 0) (𝓝 (1/8)) := by
  have h := (hasDerivAt_id' (0:ℝ)).div_const (2*√2)
  have hd : HasDerivAt (fun u ↦ tanh (u/(2*√2))) (1/(2*√2)) (0:ℝ) := by
    simpa [Pi.div_def,tanh_eq_sinh_div_cosh] using h.sinh.div h.cosh (by simp)
  have h' : Tendsto (fun u ↦ tanh (u/(2*√2))/u) (𝓝[≠] 0) (𝓝 (1/(2*√2))) := by
    simpa [slope_def_field,slope_fun_def_field] using hd.tendsto_slope
  have he : (1/(2*√2))^2 = (1:ℝ)/8 := by norm_num [div_pow,mul_pow]
  simpa only [Quartet.lower,div_pow,he] using h'.pow 2

theorem upper_leading :
    Tendsto (fun u : ℝ ↦ upper 2 u / u^2) (𝓝[≠] 0) (𝓝 (1/8)) := by
  have hd : HasDerivAt (fun t : ℝ ↦ 1 - exp (-(t/8))) (1/8) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).div_const 8).neg.exp.const_sub 1)
  have hh : Tendsto (fun u : ℝ ↦ u^2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (continuousAt_id (x:=(0:ℝ))).tendsto.pow 2 |>.mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact pow_ne_zero 2 (show u ≠ 0 from hu)
  have he (u : ℝ) : exponent 2 u = u^2/8 := by unfold exponent; norm_num; ring
  simpa [Function.comp_def, upper, he, slope_def_field] using hd.tendsto_slope.comp hh

end CertifiedAttention.ProductGrid
