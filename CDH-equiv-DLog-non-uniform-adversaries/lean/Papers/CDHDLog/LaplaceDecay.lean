import Laplace
import Vertical

/-! Transform estimates, uniform across the strip. The three integrations
by parts absorb the logarithmic derivative and give quadratic decay. -/
noncomputable section
namespace CDHDLog.Strip
open Filter MeasureTheory Set Real
open Complex (I)

theorem rapid :
    ∃ B : ℝ, 0 < B ∧ ∀ z : ℂ, |z.re| ≤ 1 →
      (1+‖z‖^3) * ‖A base z‖ ≤ B := by
  let d := deriv (deriv (deriv base))
  let C := fun f : ℝ → ℂ => (∫ x, ‖f x‖) * exp 4
  have hc : ∀ f, 0 ≤ C f := fun f => mul_nonneg
    (integral_nonneg (fun _ => norm_nonneg _)) (exp_pos _).le
  refine ⟨C base + C d + 1,by linarith [hc base,hc d],?_⟩
  intro z hz
  have he : z^3 * A base z = -A d z := by
    unfold d
    rw [pow_succ,pow_two,mul_assoc,base_test.ibp, mul_neg,mul_assoc,base_test.D.ibp,
      mul_neg,base_test.D.D.ibp]
    ring
  have hn := congrArg norm he
  rw [norm_mul,norm_pow,norm_neg] at hn
  have hu : ‖A d z‖ ≤ C d := base_test.D.D.D.A_bound hz
  have hv : ‖A base z‖ ≤ C base := base_test.A_bound hz
  linarith

def beta := -(95:ℝ)/(128*π)
def point (t : ℝ) (z : ℂ) : ℂ := 2 - I * (2 * π * z + t)
def arg (z : ℂ) : ℂ := 1 - I * (2 * π * z)
def width (t : ℝ) := 1 + log (2+|t|)

theorem point_re (t x y : ℝ) : (point t (x + y * I)).re = 2 + 2*π*y := by
  simp [point]

theorem point_im (t x y : ℝ) : (point t (x + y * I)).im = -(2*π*x+t) := by
  simp [point]

theorem arg_re (x y : ℝ) : (arg (x+y*I)).re = 1+2*π*y := by
  simp [arg]

theorem arg_large (x y : ℝ) : |x| ≤ ‖arg (x+y*I)‖ := by
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  simp only [arg,Complex.sub_im,Complex.one_im,Complex.mul_im,Complex.I_re,Complex.I_im,
    zero_mul,one_mul,zero_add,zero_sub]
  simp
  nlinarith [abs_nonneg x,pi_gt_three]

theorem heights {y : ℝ} (hy : y ∈ uIcc 0 beta) : -95/64 ≤ 2*π*y ∧ 2*π*y ≤ 0 := by
  have hb : beta ≤ 0 := by unfold beta; exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  rw [uIcc_of_ge hb] at hy
  have he : 2*π*beta = -95/64 := by unfold beta; field_simp; ring
  constructor
  · rw [← he]
    exact mul_le_mul_of_nonneg_left hy.1 (by positivity)
  · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hy.2

theorem width_one (t : ℝ) : 1 ≤ width t := by
  unfold width
  linarith [log_nonneg (show 1 ≤ 2+|t| by linarith [abs_nonneg t])]

theorem width_bound (t x y : ℝ) :
    width (point t (x+y*I)).im ≤ width t * (1 + 2 * π * |x|) := by
  have hp : 0 < 2+|t| := by positivity
  have hh : 2 + |(point t (x+y*I)).im| ≤ (2+|t|) * (1 + 2 * π * |x|) := by
    rw [point_im,abs_neg]
    have h := abs_add_le (2*π*x) t
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*π)] at h
    linarith [show 0 ≤ 2*π*|x| by positivity,show 0 ≤ |t| *(2*π*|x|) by positivity]
  have hb := log_le_log (by positivity) hh
  rw [log_mul hp.ne' (by positivity)] at hb
  have he := mul_le_mul_of_nonneg_right (width_one t) (show 0 ≤ 2*π*|x| by positivity)
  unfold width at *
  linarith [log_le_sub_one_of_pos (show 0 < 1+2*π*|x| by positivity)]

theorem decay_product (x : ℝ) {v : ℝ} (hv : |x| ≤ v) :
    (1+2*π*|x|)*(1+x^2) ≤ 20 * (1+v^3) := by
  have hn := abs_nonneg x
  have hu : |x|^3 ≤ v^3 := pow_le_pow_left₀ hn hv _
  have hx : |x| ≤ 1+v^3 := by
    nlinarith [mul_nonneg hn (sq_nonneg (|x|-1)),sq_nonneg (|x|-1)]
  have he : x^2 ≤ 1+v^3 := by
    nlinarith [sq_abs x,mul_nonneg hn (sq_nonneg (|x|-1)),sq_nonneg (|x|-1)]
  have hb : 2*π ≤ 8 := by linarith [pi_lt_four]
  have hm := mul_le_mul_of_nonneg_right hb hn
  have hp := mul_le_mul_of_nonneg_right hb (pow_nonneg hn 3)
  nlinarith [show |x| * x^2 = |x|^3 by rw [← sq_abs x]; ring,
    show 2*π*|x| * x^2 = 2*π*|x|^3 by rw [← sq_abs x]; ring, pow_nonneg (hn.trans hv) 3]

theorem transform_bound (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ t x y : ℝ, y ∈ uIcc 0 beta →
      ‖A base (arg (x+y*I)) * ZD (point t (x+y*I))‖ ≤
        C * width t * (1+x^2)⁻¹ := by
  obtain ⟨D,hd,hz⟩ := vertical rh
  obtain ⟨B,hb,ha⟩ := rapid
  refine ⟨20*B*D,by positivity,?_⟩
  intro t x y hy
  have hr := heights hy
  have hv := hz (point t (x+y*I)) (by rw [point_re]; linarith) (by rw [point_re]; linarith)
  have he := ha (arg (x+y*I)) (by rw [arg_re,abs_le]; constructor <;> linarith)
  have hh := hv.trans (mul_le_mul_of_nonneg_left (width_bound t x y) hd.le)
  have hp : 0 < width t := by linarith [width_one t]
  rw [norm_mul,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  let v := arg (x+y*I)
  calc
    _ ≤ ‖A base v‖ * (D * (width t * (1 + 2 * π * |x|))) * (1 + x^2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (norm_nonneg _)) (by positivity)
    _ = D * width t * ‖A base v‖ * ((1+2*π*|x|)*(1+x^2)) := by ring
    _ ≤ D * width t * ‖A base v‖ * (20 * (1+‖v‖^3)) :=
      mul_le_mul_of_nonneg_left (decay_product x (arg_large x y)) (by positivity)
    _ ≤ _ := by
      unfold v
      linarith [mul_le_mul_of_nonneg_left he
        (show 0 ≤ 20 * D * width t by positivity)]

#print axioms transform_bound
end CDHDLog.Strip
