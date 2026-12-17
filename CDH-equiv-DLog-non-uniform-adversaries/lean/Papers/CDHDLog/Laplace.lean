import SinglePrime

/-! Compactly supported bilateral Laplace transforms used to smooth the
Mellin integral in §3.1. -/
noncomputable section
namespace CDHDLog.Strip
open Filter MeasureTheory Metric Set Real LocalMass
open scoped ContDiff Topology

structure Test (f : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ f
  support : tsupport f ⊆ Icc (-4 : ℝ) 4

def base : ℝ → ℂ := fun u => (w₀ u:ℂ)

theorem base_test : Test base := by
  refine ⟨Complex.ofRealCLM.contDiff.comp density.smooth,?_⟩
  apply closure_minimal _ isClosed_Icc
  intro u hu
  have hh : w₀ u ≠ 0 := by
    intro he
    exact hu (by simp [base,he])
  have hs := density.support (subset_tsupport _ (Function.mem_support.mpr hh))
  exact ⟨hs.1.le,hs.2.le⟩

def A (f : ℝ → ℂ) (z : ℂ) := ∫ u : ℝ, f u * Complex.exp (z * u)

variable {f : ℝ → ℂ}

theorem Test.compact (h : Test f) : HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc ((subset_tsupport f).trans h.support)

theorem Test.D (h : Test f) : Test (deriv f) :=
  ⟨(show ContDiff ℝ (∞+1) f by simpa using h.smooth).deriv',
    tsupport_deriv_subset.trans h.support⟩

theorem Test.bound (h : Test f) {u : ℝ} (hu : f u ≠ 0) : |u| ≤ 4 :=
  abs_le.mpr (h.support (subset_tsupport _ (Function.mem_support.mpr hu)))

theorem Test.int (h : Test f) {g : ℝ → ℂ} (hg : Continuous g) :
    Integrable fun u => f u * g u :=
  (h.smooth.continuous.mul hg).integrable_of_hasCompactSupport h.compact.mul_right

theorem Test.ibp (h : Test f) (z : ℂ) : z * A f z = -A (deriv f) z := by
  let g := fun u : ℝ => Complex.exp (z*u)
  have hg (u : ℝ) : HasDerivAt g (z * g u) u := by
    simpa [g,mul_comm] using (((hasDerivAt_id' u).ofReal_comp.const_mul z).cexp)
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun u => (hg u).continuousAt
  have hf (u : ℝ) := (h.smooth.differentiable (by simp) u).hasDerivAt
  have hh := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := f) (v := g) (u' := deriv f) (v' := fun u => z*g u)
    (fun u _ => hf u) (fun u _ => hg u)
    (h.int (continuous_const.mul hc)) (h.D.int hc) (h.int hc)
  unfold A
  rw [← integral_const_mul,← hh]
  apply integral_congr_ae
  filter_upwards with u
  unfold g
  ring

theorem complex_exp_bound {z : ℂ} {u C : ℝ} (hz : |z.re| ≤ C) (hu : |u| ≤ 4) :
    ‖Complex.exp (z*u)‖ ≤ exp (4*C) := by
  rw [Complex.norm_exp,exp_le_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  have hc : 0 ≤ C := (abs_nonneg _).trans hz
  have hh := (le_abs_self (z.re*u)).trans
    ((abs_mul z.re u).le.trans (mul_le_mul hz hu (abs_nonneg _) hc))
  linarith

theorem Test.A_bound (h : Test f) {z : ℂ} (hz : |z.re| ≤ 1) :
    ‖A f z‖ ≤ (∫ u, ‖f u‖) * exp 4 := by
  unfold A
  rw [← integral_mul_const]
  apply (norm_integral_le_integral_norm _).trans
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    ((h.smooth.continuous.integrable_of_hasCompactSupport h.compact).norm.mul_const _) ?_
  filter_upwards with u
  rw [norm_mul]
  by_cases hu : f u = 0
  · simp [hu]
  · exact mul_le_mul_of_nonneg_left (by simpa using complex_exp_bound hz (h.bound hu)) (norm_nonneg _)

theorem Test.A_diff (h : Test f) : Differentiable ℂ (A f) := by
  intro z
  let F := fun (s : ℂ) (u : ℝ) => f u * Complex.exp (s*u)
  let G := fun (s : ℂ) (u : ℝ) => f u * (Complex.exp (s*u) * u)
  have hF (s : ℂ) : Integrable (F s) := h.int (by fun_prop)
  have hG (s : ℂ) : Integrable (G s) := h.int (by fun_prop)
  let C := exp (4 * (‖z‖+1)) * 4
  have hb (u : ℝ) (s : ℂ) (hs : s ∈ ball z 1) : ‖G s u‖ ≤ ‖f u‖ * C := by
    unfold G C
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    by_cases hu : f u = 0
    · simp [hu]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have he : |s.re| ≤ ‖z‖+1 := by
      rw [mem_ball,dist_eq_norm] at hs
      linarith [Complex.abs_re_le_norm s,norm_le_norm_sub_add s z]
    exact mul_le_mul (complex_exp_bound he (h.bound hu)) (h.bound hu) (abs_nonneg _) (exp_pos _).le
  have hd (u : ℝ) (s : ℂ) : HasDerivAt (fun s => F s u) (G s u) s := by
    simpa [F,G] using ((((hasDerivAt_id' s).mul_const (u:ℂ)).cexp).const_mul (f u))
  have hi : Integrable (fun u => ‖f u‖ * C) := (h.smooth.continuous.integrable_of_hasCompactSupport h.compact).norm.mul_const C
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (ball_mem_nhds z (by norm_num : (0:ℝ) < 1))
    (Eventually.of_forall fun s => (hF s).aestronglyMeasurable) (hF z)
    (hG z).aestronglyMeasurable (Eventually.of_forall hb) hi
    (Eventually.of_forall fun u s _ => hd u s)).2.differentiableAt

#print axioms Test.ibp
#print axioms Test.A_diff
end CDHDLog.Strip
