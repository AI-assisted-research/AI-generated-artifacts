import Smoothed

/-! The simple pole contributes exactly ψ(t), using Fubini with the
Laplace representation of 1/(s−1). -/
noncomputable section
namespace CDHDLog.Strip
open Filter MeasureTheory Set Real LocalMass
open Complex (I)

def pole (b t x : ℝ) := H b t x * (point t x - 1)⁻¹
def inner (b t x y : ℝ) := H b t x * Complex.exp ((1 - point t x) * y)

theorem inner_int (b t : ℝ) :
    Integrable (Function.uncurry (inner b t)) (volume.prod (volume.restrict (Ioi 0))) := by
  refine ((H_int b t).norm.mul_prod (integrableOn_exp_neg_Ioi 0)).mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    unfold Function.uncurry inner
    apply Continuous.mul ((H_cont b t).comp continuous_fst)
    unfold point
    fun_prop
  · filter_upwards with xy
    rcases xy with ⟨x,y⟩
    change ‖inner b t x y‖ ≤ ‖H b t x‖ * exp (-y)
    rw [inner,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero,Complex.sub_re,Complex.one_re,point_real]
    norm_num

theorem pole_eq (b t x : ℝ) : pole b t x = ∫ y in Ioi 0, inner b t x y := by
  have hh : (1-point t x).re < 0 := by rw [Complex.sub_re,Complex.one_re,point_real]; norm_num
  rw [pole]
  unfold inner
  rw [integral_const_mul,integral_exp_mul_complex_Ioi hh]
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero]
  rw [show 1-point t x = -(point t x-1) by ring,div_neg,neg_div,neg_neg,one_div]

theorem pole_int (b t : ℝ) : Integrable (pole b t) := by
  rw [funext (pole_eq b t)]
  exact (inner_int b t).integral_prod_left

theorem pole_value {b : ℝ} (hb : 4 < b) (t : ℝ) :
    (∫ x, pole b t x) = psi w₀ t := by
  rw [funext (pole_eq b t),integral_integral_swap (inner_int b t)]
  change (∫ y in Ioi (0:ℝ), ∫ x : ℝ, H b t x * Complex.exp ((1-point t x)*y)) = _
  simp_rw [extract]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact integral_sub_right_eq_self (fun y => base y * phase t y) b
  · intro y hy
    have hh : base (y-b) = 0 := by
      by_contra ht
      have := (abs_le.mp (base_test.bound ht)).1
      rw [mem_Ioi] at hy
      linarith
    rw [raw,hh,zero_mul]

#print axioms pole_value
end CDHDLog.Strip
