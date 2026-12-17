import MassParameters

/-! Section 3.1, pp. 2–3. Construct a smooth even probability density
and apply the normalization estimate in Lemma 3. -/
noncomputable section
namespace CDHDLog.LocalMass
open Filter MeasureTheory Real

def bump : ContDiffBump (0:ℝ) := ⟨3, 7/2, by norm_num, by norm_num⟩
def w₀ : ℝ → ℝ := bump.normed volume

theorem density : Density w₀ := by
  refine ⟨bump.contDiff_normed, bump.nonneg_normed, bump.normed_neg, ?_, ?_, bump.integral_normed⟩
  · unfold w₀
    rw [bump.tsupport_normed_eq]
    intro x h
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at h
    change -(7/2:ℝ) ≤ x ∧ x ≤ 7/2 at h
    exact ⟨by linarith, by linarith⟩
  · intro x
    have hh := bump.normed_le_div_measure_closedBall_rIn volume x
    rw [Measure.real,Real.volume_closedBall] at hh
    norm_num [bump] at hh
    exact hh

theorem normalizes {w : ℝ → ℝ} (hw : Density w) (rh : RiemannHypothesis)
    (an : Lemma3) : ∀ᶠ L in atTop, 99/100 ≤ Z w (Y L) := by
  obtain ⟨C,hC,h⟩ := an rh w hw
  refine tendsto_Y.eventually (show ∀ᶠ x in atTop, 99/100 ≤ Z w x from ?_)
  filter_upwards [h,eventually_gt_atTop (0 : ℝ),
    tendsto_sqrt_atTop.eventually
      ((isLittleO_pow_log_id_atTop (n := 2)).bound
        (show 0 < 1 / (400*C) by positivity))] with x hx hpos hu
  have hs := Real.sqrt_pos.mpr hpos
  change ‖log (√x) ^ 2‖ ≤ 1 / (400 * C) * ‖√x‖ at hu
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),abs_of_pos hs,
    Real.log_sqrt hpos.le] at hu
  field_simp at hu
  have hb : C * log x ^ 2 / √x ≤ 1/100 := by
    field_simp
    linarith
  linarith [(abs_le.mp hx.2.1).1]

#print axioms density
#print axioms normalizes
end CDHDLog.LocalMass
