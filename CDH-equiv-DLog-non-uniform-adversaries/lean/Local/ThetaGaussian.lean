import ThetaIntegral

/-! Squaring the Gaussian integral removes the square-root choice. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

open MeasureTheory Complex

def bell (A C : ℂ) (z : ℝ) := ray (A*z^2 + C*z)

theorem bell_cont (A C : ℂ) : Continuous (bell A C) := by unfold bell ray; fun_prop

theorem bell_coeff {A : ℂ} (ha : 0 < A.im) : (A*(π*I)).re < 0 := by
  rw [← mul_assoc,mul_I_re,Complex.mul_im]; simp; positivity

theorem bell_eq (A C : ℂ) :
    bell A C = fun z : ℝ => Complex.exp (A*(π*I)*z^2 + C*(π*I)*z + 0) := by
  funext z; rw [bell,ray]; congr 1; ring

theorem bell_int {A : ℂ} (ha : 0 < A.im) (C : ℂ) : Integrable (bell A C) := by
  rw [bell_eq]; exact integrable_cexp_quadratic' (bell_coeff ha) _ _

theorem bell_sq {A : ℂ} (ha : 0 < A.im) (C : ℂ) :
    (∫ x, bell A C x)^2 = I/A * ray (-(C^2)/(2*A)) := by
  have hn : A ≠ 0 := fun h => by simp [h] at ha
  have hpi : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h (z : ℂ) : (z^(1/2:ℂ))^2 = z := by
    rw [← Complex.cpow_nat_mul]; norm_num
  rw [bell_eq,integral_cexp_quadratic (bell_coeff ha),mul_pow,h,← Complex.exp_nat_mul,ray]
  congr 1
  · field_simp
    simp [I_sq]
  · congr 1; push_cast; field_simp; ring

def part (p : ℕ) (r : ℝ) (x : ℂ) := bell (r*x^2) (-p*r)

theorem part_sq {r : ℝ} {x : ℂ} {p : ℕ} (h : 0 < ((r:ℂ)*x^2).im)
    (hx : x * conj x = p) :
    (∫ y, part p r x y)^2 = I/(r*x^2) * ray (-r*(conj x)^2/2) := by
  have hr : r ≠ 0 := fun he => by simp [he] at h
  have hn : x ≠ 0 := fun he => by simp [he] at h
  rw [part,bell_sq h]
  congr 2; rw [← hx]
  have hr' := Complex.ofReal_ne_zero.mpr hr
  field_simp

#print axioms part_sq
end CDHDLog.HyperII.Series
