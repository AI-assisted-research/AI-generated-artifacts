import ThetaKernel

/-! Locally normally convergent series on the complex plane of dimension two.
Schwarz's inequality gives a summable derivative bound on each smaller ball. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

open Metric

def Normal {ι : Type} (f : ι → Plane → ℂ) :=
  ∀ R : ℝ, ∃ u : ι → ℝ, Summable u ∧ ∀ i z, ‖z‖ ≤ R → ‖f i z‖ ≤ u i

variable {ι : Type} {f : ι → Plane → ℂ}

theorem Normal.summable (hf : Normal f) (z : Plane) : Summable (fun i => f i z) := by
  obtain ⟨_,hu,h⟩ := hf ‖z‖
  exact hu.of_norm_bounded fun i => h i z le_rfl

theorem Normal.diff (hf : Normal f) (hd : ∀ i, Differentiable ℂ (f i)) :
    Differentiable ℂ (fun z => ∑' i, f i z) := by
  intro z
  obtain ⟨u,hu,h⟩ := hf (‖z‖+2)
  have he (i : ι) (x : Plane) (hx : x ∈ ball z 1) :
      ‖fderiv ℂ (f i) x‖ ≤ 2*u i := by
    have H : Set.MapsTo (f i) (ball x 1) (closedBall (f i x) (2*u i)) := by
      intro y hy
      rw [mem_closedBall]
      have hyx := mem_ball.mp hy
      have hxz := mem_ball.mp hx
      have hyz := dist_triangle y x z
      refine (dist_le_norm_add_norm _ _).trans ?_
      rw [two_mul]
      exact add_le_add (h i y (by simpa using
        (show dist y 0 ≤ dist z 0 + 2 by linarith [dist_triangle y z 0])))
        (h i x (by simpa using
        (show dist x 0 ≤ dist z 0 + 2 by linarith [dist_triangle x z 0])))
    simpa using Complex.norm_fderiv_le_div_of_mapsTo_ball
      (hd i).differentiableOn H zero_lt_one
  exact (hasFDerivAt_tsum_of_isPreconnected (hu.mul_left 2) isOpen_ball
    (convex_ball z 1).isPreconnected (fun i x _ => (hd i x).hasFDerivAt)
    he (mem_ball_self zero_lt_one) (hf.summable z) (mem_ball_self zero_lt_one)).differentiableAt

theorem exp_sum_Z : Summable (fun m : ℤ => Real.exp (-|(m:ℝ)|)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  simp [Real.summable_exp_neg_nat]

theorem grid_bound (B : ℝ) :
    Summable (fun m : Z => Real.exp (B - |(m.1:ℝ)| - |(m.2:ℝ)|)) := by
  simp_rw [sub_eq_add_neg,add_assoc,Real.exp_add]
  exact (exp_sum_Z.mul_of_nonneg exp_sum_Z (fun _ => (Real.exp_pos _).le)
    (fun _ => (Real.exp_pos _).le)).mul_left _

theorem cast_norm (m : Z) : |(m.1:ℝ)| + |(m.2:ℝ)| ≤ 2*‖castZ m‖ := by
  rw [two_mul,Prod.norm_def]
  simp only [castZ,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Real.norm_eq_abs]
  exact add_le_add (le_max_left _ _) (le_max_right _ _)

theorem quad_bound (t b : ℝ) {a : ℝ} (ha : 0 < a) :
    -(a*t^2) + b*t ≤ b^2/(4*a) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (2*a*t-b)]

#print axioms Normal.diff
end CDHDLog.HyperII.Series
