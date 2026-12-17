import Mathlib

/-! Compare the nonzero discriminant in HyperII, Theorem 1.1 with the
squarefree hypothesis of the Cantor implementation. The actual degree
of the derivative can be smaller in positive characteristic. -/
noncomputable section
namespace CDHDLog.HyperII.Picard
open Polynomial
variable {K : Type} [Field K] [PerfectField K] {f : K[X]}

theorem nonzero_discr (hf : f.natDegree = 5) : f.discr ≠ 0 ↔ Squarefree f := by
  have hn : f ≠ 0 := by intro h; simp [h] at hf
  have hl : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hn
  have hr := resultant_deriv (natDegree_pos_iff_degree_pos.mp (show 0 < f.natDegree by omega))
  let k := (f.natDegree - 1) - f.derivative.natDegree
  have he : f.derivative.natDegree + k = f.natDegree - 1 :=
    Nat.add_sub_of_le (natDegree_derivative_le f)
  have hc := resultant_add_right_deg f f.derivative f.natDegree f.derivative.natDegree k le_rfl
  rw [he,hr,coeff_natDegree] at hc
  have hd := congrArg (fun z : K => z ≠ 0) hc
  have hsign : (-1:K) ^ (f.natDegree * (f.natDegree - 1) / 2) ≠ 0 := pow_ne_zero _ (by simp)
  simp [mul_eq_zero,hsign,hl,pow_ne_zero k hl,resultant_eq_zero_iff,hn] at hd
  rw [← PerfectField.separable_iff_squarefree]
  exact hd

#print axioms nonzero_discr
end CDHDLog.HyperII.Picard
