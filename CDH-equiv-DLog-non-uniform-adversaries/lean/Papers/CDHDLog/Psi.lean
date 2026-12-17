import Distinct

/-! Section 3.2, low frequencies. Smoothness gives first-order Fourier
decay. A compact-frequency lower bound above −1 suffices for odd k. -/
noncomputable section
namespace CDHDLog.LocalMass
open MeasureTheory Real
open scoped FourierTransform ComplexConjugate

theorem w₀_int : Integrable w₀ := bump.integrable_normed

theorem psi_int (t : ℝ) : Integrable fun u => (w₀ u:ℂ) * phase t u := by
  apply w₀_int.ofReal.mul_bdd (c := 1)
  · apply Continuous.aestronglyMeasurable
    unfold phase
    fun_prop
  · exact Filter.Eventually.of_forall fun _ => (norm_phase _ _).le

theorem norm_psi (t : ℝ) : ‖psi w₀ t‖ ≤ 1 := by
  unfold psi
  apply (norm_integral_le_integral_norm _).trans
  simp only [norm_mul,norm_phase,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (density.nonneg _)]
  exact density.mass.le

theorem psi_real (t : ℝ) : ((psi w₀ t).re : ℂ) = psi w₀ t := by
  apply Complex.conj_eq_iff_re.mp
  unfold psi
  rw [← integral_conj]
  conv_rhs => rw [← integral_neg_eq_self]
  apply integral_congr_ae
  filter_upwards with x
  simp only [map_mul,phase,← Complex.exp_conj,Complex.conj_ofReal,Complex.conj_I,
    density.even,Complex.ofReal_neg]
  congr 2
  ring

theorem psi_re (t : ℝ) :
    (psi w₀ t).re = ∫ u, w₀ u * Real.cos (t*u) := by
  change RCLike.re (∫ u, (w₀ u:ℂ) * phase t u) = _
  rw [← integral_re (psi_int t)]
  apply integral_congr_ae
  filter_upwards with u
  change ((w₀ u:ℂ) * phase t u).re = _
  unfold phase
  rw [show Complex.I * (t : ℂ) * u = ((t * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re]

theorem cos_int (t : ℝ) : Integrable fun u => w₀ u * Real.cos (t*u) := by
  apply w₀_int.mul_bdd (c := 1)
  · apply Continuous.aestronglyMeasurable
    fun_prop
  · exact Filter.Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _

theorem psi_quadratic (t : ℝ) : 1 - 8*t^2 ≤ (psi w₀ t).re := by
  rw [psi_re]
  calc
    _ = ∫ u, w₀ u * (1 - 8*t^2) := by rw [integral_mul_const,density.mass,one_mul]
    _ ≤ _ := by
      apply integral_mono (w₀_int.mul_const _) (cos_int t)
      intro u
      dsimp
      by_cases h : w₀ u = 0
      · simp [h]
      have hu := density.support (subset_tsupport _ (Function.mem_support.mpr h))
      have hs : u^2 ≤ 16 := by nlinarith [hu.1,hu.2]
      apply mul_le_mul_of_nonneg_left _ (density.nonneg _)
      refine le_trans ?_ one_sub_sq_div_two_le_cos
      nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg t)]

theorem psi_gap (B : ℝ) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ t : ℝ, |t| ≤ B → -ρ ≤ (psi w₀ t).re := by
  let g := fun u : ℝ => max 0 (2 - (B*u)^2/2)
  have hc : Continuous g := by unfold g; fun_prop
  have hn : ∀ u, 0 ≤ g u := fun u => le_max_left _ _
  have hi : Integrable fun u => w₀ u * g u := by
    refine w₀_int.mul_bdd hc.aestronglyMeasurable (c := 2) ?_
    filter_upwards with u
    rw [Real.norm_eq_abs,abs_of_nonneg (hn u)]
    exact max_le (by norm_num) (by linarith [sq_nonneg (B*u)])
  have hz : w₀ 0 ≠ 0 := by
    rw [← Function.mem_support]
    unfold w₀
    rw [bump.support_normed_eq]
    exact Metric.mem_ball_self bump.rOut_pos
  let D := ∫ u, w₀ u * g u
  have hp : 0 < D := integral_pos_of_integrable_nonneg_nonzero
    (density.smooth.continuous.mul hc) hi (fun u => mul_nonneg (density.nonneg u) (hn u))
    (x := 0) (by simp [hz,g])
  refine ⟨1 - min D (1/2),by linarith [min_le_right D (1/2)],by
    linarith [lt_min hp (by norm_num : (0:ℝ) < 1/2)],?_⟩
  intro t ht
  have he : D ≤ ∫ u, w₀ u + w₀ u * Real.cos (t*u) := by
    apply integral_mono hi (w₀_int.add (cos_int t))
    intro u
    dsimp
    have hh : g u ≤ 1 + Real.cos (t*u) := by
      have hh := (abs_le.mp ht)
      have hs : t^2 ≤ B^2 := by nlinarith
      exact max_le (by linarith [neg_one_le_cos (t*u)]) (by
        nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg u),
          one_sub_sq_div_two_le_cos (x := t*u)])
    nlinarith [mul_le_mul_of_nonneg_left hh (density.nonneg u)]
  rw [integral_add w₀_int (cos_int t),density.mass,← psi_re] at he
  linarith [min_le_left D (1/2)]

def primeWindow : SchwartzMap ℝ ℂ :=
  (bump.hasCompactSupport_normed (μ := volume) |>.comp_left (g := Complex.ofReal) (by simp))
    |>.toSchwartzMap (Complex.ofRealCLM.contDiff.comp bump.contDiff_normed)

theorem psi_decay : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| * ‖psi w₀ t‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := (𝓕 primeWindow : SchwartzMap ℝ ℂ).decay 1 0
  refine ⟨2 * π * C,by positivity,?_⟩
  intro t
  have ht := h (-t / (2 * π))
  rw [norm_iteratedFDeriv_zero,pow_one,Real.norm_eq_abs,abs_div,abs_neg,
    abs_of_pos (by positivity : 0 < 2*π),SchwartzMap.fourier_coe] at ht
  have he : 𝓕 (primeWindow : ℝ → ℂ) (-t/(2*π)) = psi w₀ t := by
    rw [Real.fourier_eq']
    apply integral_congr_ae
    filter_upwards with u
    rw [smul_eq_mul,Real.inner_apply,mul_comm]
    unfold phase
    change (w₀ u:ℂ) * _ = _
    rw [show -2 * π * (u * (-t / (2 * π))) = t*u by field_simp]
    congr 2
    push_cast
    ring
  rw [he,div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 2*π)] at ht
  linarith

#print axioms psi_decay
#print axioms psi_gap
end CDHDLog.LocalMass
