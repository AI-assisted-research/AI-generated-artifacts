import ThetaKernel

/-! Separating a two-dimensional integral in the two real embeddings.
The determinant factor is the difference of the two traces. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

open MeasureTheory Filter

theorem shear (s : ℝ) {h : R2 → ℂ} (hc : Continuous h) (hh : Integrable h) :
    let k (q : R2) := h (q.1+s*q.2,q.2)
    Integrable k ∧ (∫ q, k q) = ∫ q, h q := by
  intro k
  have hk : Continuous k := by unfold k; fun_prop
  have hi : Integrable k := by
    apply (integrable_prod_iff' hk.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [hh.prod_left_ae] with y hy
      exact hy.comp_add_right (s*y)
    · have he (y : ℝ) : (∫ x, ‖k (x,y)‖) = ∫ x, ‖h (x,y)‖ :=
        integral_add_right_eq_self (fun x => ‖h (x,y)‖) (s*y)
      simp_rw [he]; exact hh.norm.integral_prod_right
  refine ⟨hi,?_⟩
  have he (y : ℝ) : (∫ x, k (x,y)) = ∫ x, h (x,y) :=
    integral_add_right_eq_self (fun x => h (x,y)) (s*y)
  exact (integral_prod_symm _ hi).trans (by simp_rw [he]; exact (integral_prod_symm _ hh).symm)

theorem stretch {r : ℝ} (hr : 0 < r) (g : ℝ → ℂ) (x : ℝ) :
    (∫ y : ℝ, g (x+r*y)) = (r:ℂ)⁻¹ * ∫ y, g y := by
  rw [Measure.integral_comp_mul_left (fun y => g (x+y)) r,integral_add_left_eq_self,
    abs_of_pos (inv_pos.mpr hr),Complex.real_smul,Complex.ofReal_inv]

theorem stretch_norm {r : ℝ} (hr : 0 < r) (g : ℝ → ℂ) (x : ℝ) :
    (∫ y : ℝ, ‖g (x+r*y)‖) = r⁻¹ * ∫ y, ‖g y‖ := by
  rw [Measure.integral_comp_mul_left (fun y => ‖g (x+y)‖) r,
    integral_add_left_eq_self (fun y => ‖g y‖),abs_of_pos (inv_pos.mpr hr),smul_eq_mul]

theorem separate_integral {t s : ℝ} (ht : s < t) {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hfi : Integrable f) (hgi : Integrable g) :
    let k (q : R2) := f (ev t q) * g (ev s q)
    Integrable k ∧ (∫ q, k q) = ((∫ y, f y) * (∫ y, g y)) / ((t:ℂ)-s) := by
  intro k
  let r := t-s
  have hr : 0 < r := sub_pos.mpr ht
  let h (q : R2) := g q.1 * f (q.1+r*q.2)
  have hc : Continuous h := by unfold h; fun_prop
  have hi : Integrable h := by
    apply (integrable_prod_iff hc.aestronglyMeasurable).mpr
    constructor
    · exact Eventually.of_forall fun x => ((hfi.comp_add_left x).comp_mul_left' hr.ne').const_mul (g x)
    · simp only [h,norm_mul,integral_const_mul,stretch_norm hr]
      exact hgi.norm.mul_const _
  have he : k = fun q => h (q.1+s*q.2,q.2) := by
    funext q; unfold k h r ev; dsimp; rw [mul_comm]; congr 2; ring
  obtain ⟨hk,heq⟩ := shear s hc hi
  rw [he]
  refine ⟨hk,heq.trans ?_⟩
  refine (integral_prod _ hi).trans ?_
  simp only [h,integral_const_mul,stretch hr,integral_mul_const,r,Complex.ofReal_sub]
  ring

#print axioms separate_integral
end CDHDLog.HyperII.Series
