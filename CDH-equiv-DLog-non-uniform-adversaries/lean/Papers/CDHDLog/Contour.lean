import Analytics

/-! Shift the real line inside a horizontal strip with quadratic decay.
The proof applies Cauchy's theorem to a rectangle with real endpoints ±T. -/
noncomputable section
namespace CDHDLog.Strip
open Filter MeasureTheory Complex Set
open scoped Topology

theorem side_zero {b C : ℝ} {f : ℂ → ℂ}
    (h : ∀ x y : ℝ, y ∈ uIcc 0 b → ‖f (x + y * I)‖ ≤ C * (1+x^2)⁻¹)
    {w : ℝ → ℝ} (hw : ∀ x, (w x)^2 = x^2) :
    Tendsto (fun T => ∫ y : ℝ in 0..b, f (w T + y * I)) atTop (𝓝 0) := by
  have ht : Tendsto (fun T : ℝ => 1 + T^2) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards with T
    change T ≤ 1 + T^2
    nlinarith [sq_nonneg (T-1)]
  have he := ((tendsto_inv_atTop_zero.comp ht).const_mul C).mul_const |b-0|
  rw [mul_zero,zero_mul] at he
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) _ he
  intro T
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro y hy
  simpa [hw] using h (w T) y (uIoc_subset_uIcc hy)

theorem shift_line {b C : ℝ} {f : ℂ → ℂ}
    (hd : ∀ z : ℂ, z.im ∈ uIcc 0 b → DifferentiableAt ℂ f z)
    (h : ∀ x y : ℝ, y ∈ uIcc 0 b → ‖f (x + y * I)‖ ≤ C * (1+x^2)⁻¹) :
    (∫ x : ℝ, f x) = ∫ x : ℝ, f (x + b*I) := by
  have hi (y : ℝ) (hy : y ∈ uIcc 0 b) : Integrable fun x : ℝ => f (x + y*I) := by
    have hc : Continuous fun x : ℝ => f (x + y*I) := by
      rw [continuous_iff_continuousAt]
      intro x
      exact (hd _ (by simpa using hy : ((x:ℂ)+y*I).im ∈ uIcc 0 b)).continuousAt.comp
        (f := fun x : ℝ => (x:ℂ) + y*I) (by fun_prop)
    exact (integrable_inv_one_add_sq.const_mul C).mono' hc.aestronglyMeasurable
      (Eventually.of_forall fun x => h x y hy)
  have hi0 : Integrable fun x : ℝ => f x := by simpa using hi 0 left_mem_uIcc
  have h₀ := intervalIntegral_tendsto_integral hi0 tendsto_neg_atTop_atBot tendsto_id
  have h₁ := intervalIntegral_tendsto_integral (hi b right_mem_uIcc) tendsto_neg_atTop_atBot tendsto_id
  have h₂ := (side_zero h (w := id) (fun _ => rfl)).const_mul I
  have h₃ := (side_zero h (w := fun x => -x) (fun _ => neg_sq _)).const_mul I
  have ht := ((h₀.sub h₁).add h₂).sub h₃
  simp only [mul_zero,add_zero,sub_zero,id_eq] at ht
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique ht
  apply tendsto_const_nhds.congr
  intro T
  have hh := integral_boundary_rect_eq_zero_of_differentiableOn f (-T) (T+b*I)
    (fun z hz => (hd z (by simpa using (mem_reProdIm.mp hz).2)).differentiableWithinAt)
  simpa only [neg_im,ofReal_im,neg_zero,ofReal_zero,zero_mul,add_zero,neg_re,
    ofReal_re,add_re,mul_re,I_re,mul_zero,I_im,sub_zero,add_im,mul_im,mul_one,
    zero_add,smul_eq_mul,ofReal_neg] using hh.symm

#print axioms shift_line
end CDHDLog.Strip
