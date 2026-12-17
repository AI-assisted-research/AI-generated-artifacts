import LaplaceDecay
import Contour

/-! Shift the pole-removed log derivative to Re s = 33/64.
Parametrize s = 2 − i(2πz+t), compatible with Mathlib Fourier inversion. -/
noncomputable section
namespace CDHDLog.Strip
open Filter MeasureTheory Set Real LocalMass
open Complex (I)

def H (b t : ℝ) (z : ℂ) := Complex.exp ((point t z - 1) * b) * A base (arg z)
def G (b t : ℝ) (z : ℂ) := H b t z * ZD (point t z)

theorem H_diff (b t : ℝ) : Differentiable ℂ (H b t) := by
  apply Differentiable.mul
  · unfold point
    fun_prop
  · exact base_test.A_diff.comp (show Differentiable ℂ arg by unfold arg; fun_prop)

theorem G_diff (rh : RiemannHypothesis) (b t : ℝ) (z : ℂ) (hz : z.im ∈ uIcc 0 beta) :
    DifferentiableAt ℂ (G b t) z := by
  have hr : 1/2 < (point t z).re := by
    have hh := point_re t z.re z.im
    rw [Complex.re_add_im] at hh
    linarith [heights hz]
  have hd := (ZD_holo rh).differentiableAt (isOpen_lt continuous_const Complex.continuous_re
    |>.mem_nhds (show point t z ∈ {s : ℂ | 1/2 < s.re} from hr))
  exact ((H_diff b t) z).mul (hd.comp z (show DifferentiableAt ℂ (point t) z by
    unfold point; fun_prop))

theorem G_norm (b t x y : ℝ) :
    ‖G b t (x+y*I)‖ = exp ((1+2*π*y)*b) *
      ‖A base (arg (x+y*I)) * ZD (point t (x+y*I))‖ := by
  unfold G H
  rw [mul_assoc,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,Complex.sub_re,Complex.one_re,point_re]
  ring_nf

theorem shifted (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ b t : ℝ, 0 ≤ b →
      ‖∫ x : ℝ, G b t x‖ ≤ C * width t * exp (-(31/64) * b) := by
  obtain ⟨C,hC,h⟩ := transform_bound rh
  refine ⟨C*π,by positivity,?_⟩
  intro b t hb
  have hw : 0 < width t := by linarith [width_one t]
  have hu (x y : ℝ) (hy : y ∈ uIcc 0 beta) :
      ‖G b t (x+y*I)‖ ≤ exp b * (C * width t) * (1+x^2)⁻¹ := by
    rw [G_norm,mul_assoc (exp b)]
    apply mul_le_mul _ (h t x y hy) (norm_nonneg _) (exp_pos _).le
    apply exp_le_exp.mpr
    nlinarith [(heights hy).2]
  rw [shift_line (G_diff rh b t) hu]
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫ x : ℝ, exp (-(31/64) * b) * (C * width t) * (1+x^2)⁻¹ := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        (integrable_inv_one_add_sq.const_mul _) ?_
      filter_upwards with x
      rw [G_norm,show 1+2*π*beta = -(31/64) by unfold beta; field_simp; ring,mul_assoc]
      exact mul_le_mul_of_nonneg_left (h t x beta right_mem_uIcc) (exp_pos _).le
    _ = _ := by rw [integral_const_mul,integral_univ_inv_one_add_sq]; ring

#print axioms shifted
end CDHDLog.Strip
