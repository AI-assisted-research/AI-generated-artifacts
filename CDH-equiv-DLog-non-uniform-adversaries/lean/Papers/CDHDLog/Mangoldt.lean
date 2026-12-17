import Pole

/-! Termwise inversion of the absolutely convergent von Mangoldt series. -/
noncomputable section
namespace CDHDLog.Strip
open Filter MeasureTheory Set Real LocalMass ArithmeticFunction
open scoped Topology

def lam (n : ℕ) : ℂ := (vonMangoldt n:ℂ)
def term (b t : ℝ) (n : ℕ) (x : ℝ) := H b t x * LSeries.term lam (point t x) n

theorem term_eq (b t : ℝ) (n : ℕ) (x : ℝ) :
    term b t n x = lam n * (H b t x * Complex.exp (-point t x * Real.log n)) := by
  by_cases hn : n = 0
  · simp [hn,term,lam,LSeries.term_def]
  have hc : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [term,LSeries.term_def₀ (show lam 0 = 0 by simp [lam]),Complex.cpow_def_of_ne_zero hc,
    Complex.ofReal_log (Nat.cast_nonneg _), Complex.ofReal_natCast,mul_comm (Complex.log _)]
  ring

theorem term_norm (b t : ℝ) (n : ℕ) (x : ℝ) :
    ‖term b t n x‖ = ‖H b t x‖ * ‖LSeries.term lam 2 n‖ := by
  simp [term,LSeries.norm_term_eq,point_real]

theorem term_int (b t : ℝ) (n : ℕ) : Integrable (term b t n) := by
  refine ((H_int b t).norm.mul_const ‖LSeries.term lam 2 n‖).mono' ?_
    (Eventually.of_forall fun x => (term_norm b t n x).le)
  apply Continuous.aestronglyMeasurable
  rw [funext (term_eq b t n)]
  apply Continuous.const_mul
  apply Continuous.mul (H_cont _ _)
  unfold point
  fun_prop

theorem lam_sum : Summable (fun n => ‖LSeries.term lam 2 n‖) := by
  have hh : Summable (LSeries.term lam 2) := LSeriesSummable_vonMangoldt (by norm_num)
  exact hh.norm

def smooth (b t : ℝ) (n : ℕ) := lam n / n * raw b t (Real.log n)

theorem term_value (b t : ℝ) (n : ℕ) : (∫ x, term b t n x) = smooth b t n := by
  rw [funext (term_eq b t n),integral_const_mul,extract_term,smooth]
  by_cases hn : n = 0
  · simp [hn,lam]
  rw [exp_neg,exp_log (by exact_mod_cast Nat.pos_of_ne_zero hn),Complex.ofReal_inv,Complex.ofReal_natCast,
    div_eq_mul_inv,mul_assoc]

theorem series_int (b t : ℝ) :
    Integrable fun x : ℝ => H b t x * LSeries lam (point t x) := by
  refine ((H_int b t).norm.mul_const (∑' n, ‖LSeries.term lam 2 n‖)).mono' ?_ ?_
  · have hm (n : ℕ) := (term_int b t n).aestronglyMeasurable
    have hh : AEStronglyMeasurable (fun x => ∑' n : ℕ, term b t n x) volume := AEStronglyMeasurable.tsum hm
    simp_rw [term,tsum_mul_left] at hh
    exact hh
  · filter_upwards with x
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have h : Summable (LSeries.term lam (point t x)) := LSeriesSummable_vonMangoldt
      (by rw [point_real]; norm_num)
    exact (norm_tsum_le_tsum_norm h.norm).trans (le_of_eq
      (tsum_congr fun n => by simp [LSeries.norm_term_eq,point_real]))

theorem series_value (b t : ℝ) :
    (∫ x : ℝ, H b t x * LSeries lam (point t x)) = ∑' n, smooth b t n := by
  have hh : Summable fun n => ∫ x, ‖term b t n x‖ := by
    simp_rw [term_norm,integral_mul_const]
    exact lam_sum.mul_left _
  have ht := integral_tsum_of_summable_integral_norm (term_int b t) hh
  simp_rw [term_value] at ht
  simp_rw [term,tsum_mul_left] at ht
  exact ht.symm

theorem ZD_eq {s : ℂ} (hs : 1 < s.re) :
    ZD s = (s-1)⁻¹ - LSeries lam s := by
  have hn : s ≠ 1 := by intro h; rw [h] at hs; norm_num at hs
  have he : riemannZeta₁ =ᶠ[𝓝 s] (fun z => z-1)*riemannZeta := by
    filter_upwards [eventually_ne_nhds hn] with z hz
    exact pole_removed hz
  have hd := ((hasDerivAt_id' s).sub_const 1).mul (differentiableAt_riemannZeta hn).hasDerivAt
  have hu : LSeries lam s = -deriv riemannZeta s / riemannZeta s :=
    LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  rw [ZD,he.deriv_eq,hd.deriv,pole_removed hn,hu]
  have hh := sub_ne_zero.mpr hn
  have hz := riemannZeta_ne_zero_of_one_lt_re hs
  field_simp
  ring

theorem smoothed_identity {b : ℝ} (hb : 4 < b) (t : ℝ) :
    (∫ x : ℝ, G b t x) = psi w₀ t - ∑' n, smooth b t n := by
  rw [← pole_value hb,← series_value,← integral_sub (pole_int _ _) (series_int _ _)]
  apply integral_congr_ae
  filter_upwards with x
  rw [G,ZD_eq (by rw [point_real]; norm_num : 1 < (point t x).re),mul_sub,pole]

#print axioms smoothed_identity
end CDHDLog.Strip
