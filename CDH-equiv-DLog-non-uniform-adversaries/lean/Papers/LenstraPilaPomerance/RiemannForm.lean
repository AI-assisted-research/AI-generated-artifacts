import PeriodBasis

/-! Riemann form for the analytic torus. The Hermitian pairing is
complex linear in its first argument. Its imaginary part on periods is
the explicit principal alternating matrix of HyperII (8.3). -/
noncomputable section
namespace CDHDLog.HyperII.Period
open Matrix CDHDLog.HyperII.Lattice
open scoped ComplexConjugate

variable {p : ℕ} [Fact p.Prime] {a b : ℤ} (c : CMRoots p a b)

def gap : ℝ := 2*(c.x:ℂ).re - 2*(c.u:ℂ).re
def scaleX : ℝ := (c.x:ℂ).im * gap c
def scaleU : ℝ := (c.u:ℂ).im * (-gap c)

theorem gap_pos : 0 < gap c := by unfold gap; linarith [c.ordered]
theorem left_pos : 0 < scaleX c := mul_pos c.upper (gap_pos c)
theorem right_pos : 0 < scaleU c := mul_pos_of_neg_of_neg c.lower (neg_neg_of_pos (gap_pos c))

def hermitian (z w : Plane) :=
  z.1 * conj w.1 / scaleX c + z.2 * conj w.2 / scaleU c

theorem hermitian_add (z y w : Plane) :
    hermitian c (z+y) w = hermitian c z w + hermitian c y w := by
  simp only [hermitian,Prod.fst_add,Prod.snd_add]
  ring

theorem hermitian_linear (α : ℂ) (z w : Plane) :
    hermitian c (α • z) w = α * hermitian c z w := by
  simp [hermitian]
  ring

theorem hermitian_star (z w : Plane) : conj (hermitian c z w) = hermitian c w z := by
  simp [hermitian,mul_comm]

theorem hermitian_pos (z : Plane) (hz : z ≠ 0) : 0 < (hermitian c z z).re := by
  have hx := left_pos c
  have hu := right_pos c
  simp only [hermitian,Complex.mul_conj,← Complex.ofReal_div,← Complex.ofReal_add,Complex.ofReal_re]
  by_cases h : z.1 = 0
  · have hh : z.2 ≠ 0 := fun he => hz (Prod.ext h he)
    exact add_pos_of_nonneg_of_pos (div_nonneg (Complex.normSq_nonneg _) hx.le) (div_pos (Complex.normSq_pos.mpr hh) hu)
  · exact add_pos_of_pos_of_nonneg (div_pos (Complex.normSq_pos.mpr h) hx) (div_nonneg (Complex.normSq_nonneg _) hu.le)

def skewTerm (t : ℝ) (z w : Space) :=
  (z 2 + t*z 3)*(w 0+t*w 1)-(z 0+t*z 1)*(w 2+t*w 3)

theorem skew_component (x : ℂ) (z w : Space) :
    (component x z * conj (component x w)).im = x.im * skewTerm (2*x.re) z w := by
  simp only [component,Complex.mul_im,Complex.mul_re,Complex.add_im,Complex.add_re,
    Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,skewTerm]
  ring

theorem skew_difference (t s : ℝ) (z w : Space) :
    skewTerm t z w - skewTerm s z w =
      (t-s) * (z 2*w 1 + z 3*w 0 - z 0*w 3 - z 1*w 2 + (t+s)*(z 3*w 1-z 1*w 3)) := by
  unfold skewTerm
  ring

theorem imaginary (z w : Space) :
    (hermitian c (transform c z) (transform c w)).im =
      z 2*w 1 + z 3*w 0 - z 0*w 3 - z 1*w 2 + a*(z 3*w 1-z 1*w 3) := by
  change (component c.x z * conj (component c.x w) / (scaleX c : ℂ) +
    component c.u z * conj (component c.u w) / (scaleU c : ℂ)).im = _
  rw [Complex.add_im,Complex.div_ofReal_im,Complex.div_ofReal_im,skew_component,skew_component]
  rw [scaleX,scaleU,mul_div_mul_left _ _ c.upper.ne',mul_div_mul_left _ _ c.lower.ne,
    div_neg_eq_neg_div,← sub_eq_add_neg,← sub_div,skew_difference,(traces c).1]
  exact mul_div_cancel_left₀ _ (gap_pos c).ne'

theorem integral (z w : Integers) :
    (hermitian c (point c z) (point c w)).im = ((z ⬝ᵥ (L a *ᵥ w) : ℤ) : ℝ) := by
  rw [show point c z = transform c (fun i => (z i : ℝ)) from rfl,
    show point c w = transform c (fun i => (w i : ℝ)) from rfl,imaginary]
  simp [L,mulVec,dotProduct,Fin.sum_univ_succ]
  ring

theorem principal :
    ∃ B : M, B.det = 1 ∧ ∀ z w : Integers,
      (hermitian c (point c z) (point c w)).im = ((z ⬝ᵥ (B *ᵥ w) : ℤ) : ℝ) :=
  ⟨L a,unimodular a,integral c⟩

#print axioms principal
#print axioms hermitian_pos
end CDHDLog.HyperII.Period
