import Fractional

/-! Polynomial growth for the pole-removed zeta function by summation
of the constant coefficients and analytic continuation. -/
noncomputable section
namespace CDHDLog.Strip
open Filter MeasureTheory Asymptotics Set
open scoped Topology

theorem pole_removed {s : ℂ} (hs : s ≠ 1) :
    riemannZeta₁ s = (s-1)*riemannZeta s := by
  rw [riemannZeta_eq_inv_sub_mul hs, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hs),one_mul]

theorem summation {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s * (1 / (s-1) - remainder s) := by
  have hh : (fun n : ℕ => ∑ _k ∈ Finset.Icc 1 n, ‖(1:ℂ)‖) =O[atTop]
      (fun n => (n:ℝ)^(1:ℝ)) := by
    apply isBigO_of_le
    intro n
    simp [Nat.card_Icc]
  rw [← LSeries_one_eq_riemannZeta hs,
    LSeries_eq_mul_integral' (1:ℕ → ℂ) (by norm_num) hs hh]
  congr 1
  have hσ : (-s).re < -1 := by simpa
  have hi : (∫ x : ℝ in Ioi 1, (x:ℂ)^(-s)) = 1/(s-1) := by
    rw [integral_Ioi_cpow_of_lt hσ (by norm_num)]
    simp only [Complex.ofReal_one,Complex.one_cpow]
    rw [show -s+1 = -(s-1) by ring,div_neg,neg_div,neg_neg]
  rw [← hi,remainder_eq,←integral_sub (integrableOn_Ioi_cpow_of_lt hσ (by norm_num))
      (rem_integrable (by linarith : 0 < s.re))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  have hp : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [mem_Ioi.mp hx])
  have he : (x:ℂ)^(-s) = x * (x:ℂ)^(-(s+1)) := by
    rw [show -s = 1 + -(s+1) by ring,Complex.cpow_add _ _ hp,Complex.cpow_one]
  rw [he,saw,Complex.ofReal_sub]
  simp [Nat.card_Icc]
  ring

theorem euler {s : ℂ} (hs : 0 < s.re) :
    riemannZeta₁ s = s - (s-1)*s*remainder s := by
  let f := fun z : ℂ => z - (z-1)*z*remainder z
  let U := {z : ℂ | 0 < z.re}
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have ha : AnalyticOnNhd ℂ f U := by
    apply DifferentiableOn.analyticOnNhd _ ho
    intro z hz
    exact (differentiableAt_id.sub (((differentiableAt_id.sub_const 1).mul
      differentiableAt_id).mul (remainder_diff hz))).differentiableWithinAt
  have he : riemannZeta₁ =ᶠ[𝓝 (2:ℂ)] f := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually
      (lt_mem_nhds (by norm_num : (1:ℝ) < (2:ℂ).re))] with z hz
    change 1 < z.re at hz
    have hz' : z ≠ 1 := by intro h; rw [h] at hz; norm_num at hz
    rw [pole_removed hz',summation hz]
    unfold f
    have hn := sub_ne_zero.mpr hz'
    field_simp
  have h₁ : AnalyticOnNhd ℂ riemannZeta₁ U := differentiable_riemannZeta₁.differentiableOn.analyticOnNhd ho
  exact h₁.eqOn_of_preconnected_of_eventuallyEq
    ha (convex_halfSpace_re_gt 0).isPreconnected (by change 0 < (2:ℂ).re; norm_num) he hs

theorem vertical_growth {s : ℂ} (hs : 1/2 ≤ s.re) :
    ‖riemannZeta₁ s‖ ≤ 3 * (1+‖s‖)^2 := by
  rw [euler (by linarith : 0 < s.re)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  have h := norm_sub_le s 1
  rw [norm_one] at h
  have ht := mul_le_mul (mul_le_mul_of_nonneg_right h (norm_nonneg s))
    (remainder_bound hs) (norm_nonneg _) (by positivity)
  nlinarith [norm_nonneg s]

theorem ne_zero (rh : RiemannHypothesis) {s : ℂ} (hs : 1/2 < s.re) :
    riemannZeta₁ s ≠ 0 := by
  by_cases h : s = 1
  · simp [h]
  rw [pole_removed h]
  refine mul_ne_zero (sub_ne_zero.mpr h) ?_
  intro hz
  have hn : ¬∃ n : ℕ, s = -2 * (n + 1) := by
    rintro ⟨n,rfl⟩
    simp at hs
    linarith [Nat.cast_nonneg (α := ℝ) n]
  linarith [rh s hz hn h]

#print axioms vertical_growth
#print axioms ne_zero
end CDHDLog.Strip
