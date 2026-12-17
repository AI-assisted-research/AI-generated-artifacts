import Shift

/-! The inverse Mellin integral of an exponential atom on Re s = 2.
In additive coordinates this is ordinary Schwartz Fourier inversion. -/
noncomputable section
namespace CDHDLog.Strip
open Filter MeasureTheory Set Real LocalMass
open Complex (I)
open scoped FourierTransform ContDiff

def weighted : SchwartzMap ℝ ℂ :=
  (base_test.compact.mul_right (f' := fun u : ℝ => Complex.exp u)).toSchwartzMap
    (base_test.smooth.mul (Complex.ofRealCLM.contDiff.cexp))

def ft : ℝ → ℂ := 𝓕 (weighted : ℝ → ℂ)

theorem ft_int : Integrable ft := by
  rw [ft,← SchwartzMap.fourier_coe]
  exact (𝓕 weighted).integrable

theorem A_eq (x : ℝ) : A base (arg x) = ft x := by
  rw [ft,Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with u
  rw [Real.inner_apply,smul_eq_mul]
  change base u * Complex.exp (arg x * u) =
    Complex.exp _ * (base u * Complex.exp u)
  unfold arg
  rw [show (1-I*(2*(π:ℂ)*x)) * u =
      ((-2 * π * (u*x):ℝ):ℂ) * I + u by push_cast; ring,Complex.exp_add]
  ring

theorem point_real (t x : ℝ) : (point t x).re = 2 := by simp [point]

theorem H_norm (b t x : ℝ) : ‖H b t x‖ = exp b * ‖ft x‖ := by
  rw [H,A_eq,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,Complex.sub_re,Complex.one_re,point_real]
  norm_num

theorem H_cont (b t : ℝ) : Continuous fun x : ℝ => H b t x :=
  (H_diff b t).continuous.comp Complex.continuous_ofReal

theorem H_int (b t : ℝ) : Integrable fun x : ℝ => H b t x :=
  (ft_int.norm.const_mul (exp b)).mono' (H_cont b t).aestronglyMeasurable
    (Eventually.of_forall fun x => (H_norm b t x).le)

def raw (b t y : ℝ) := base (y-b) * phase t (y-b)

theorem extract (b t y : ℝ) :
    (∫ x : ℝ, H b t x * Complex.exp ((1 - point t x) * y)) = raw b t y := by
  have he := congrFun (weighted.continuous.fourierInv_fourier_eq weighted.integrable ft_int) (y-b)
  rw [Real.fourierInv_eq'] at he
  have hi :
      (∫ x : ℝ, H b t x * Complex.exp ((1 - point t x) * y)) =
      (phase t (y-b) * Complex.exp (-((y-b:ℝ):ℂ))) * weighted (y-b) := by
    rw [← he,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [H,A_eq,Real.inner_apply,smul_eq_mul]
    change _ = _ * (_ * ft x)
    unfold phase
    rw [mul_right_comm _ (ft x),← Complex.exp_add,← mul_assoc,← Complex.exp_add,← Complex.exp_add]
    congr 2
    unfold point
    push_cast
    ring
  rw [hi]
  change _ * (base (y-b) * Complex.exp ((y-b:ℝ):ℂ)) = _
  rw [Complex.exp_neg,raw]
  have hn := Complex.exp_ne_zero ((y-b:ℝ):ℂ)
  field_simp

theorem extract_term (b t y : ℝ) :
    (∫ x : ℝ, H b t x * Complex.exp (-point t x * y)) =
      (exp (-y):ℂ) * raw b t y := by
  rw [← extract b t y, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [mul_left_comm,Complex.ofReal_exp,← Complex.exp_add]
  congr 2
  push_cast
  ring

#print axioms extract_term
end CDHDLog.Strip
