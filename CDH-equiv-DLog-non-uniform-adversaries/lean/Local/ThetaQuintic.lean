import ThetaRescale

/-! The geometric quintic of the reduced theta divisor. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

open Polynomial

def branchValue (j : Five) := D.dil * D.root j + D.offset
def coeff := D.stretch ^ 2 * ∏ j, (D.slope j / D.dil)
def equation : (Res v)[X] := C D.coeff * ∏ j, (X-C (D.branchValue j))

theorem coeff_ne : D.coeff ≠ 0 := mul_ne_zero (pow_ne_zero _ D.stretch_ne)
  (Finset.prod_ne_zero_iff.mpr fun i _ => div_ne_zero (D.slope_ne i) D.dil_ne)

theorem branch_inj : Function.Injective D.branchValue := by
  intro i j h
  exact D.root_inj (mul_left_cancel₀ D.dil_ne (add_right_cancel h))

theorem equation_degree : D.equation.natDegree = 5 := by
  rw [equation,natDegree_C_mul D.coeff_ne,natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp [show Fintype.card Five = 5 by decide]

theorem equation_separable : D.equation.Separable := by
  apply ((separable_C _).mpr (isUnit_iff_ne_zero.mpr D.coeff_ne)).mul
    (separable_prod_X_sub_C_iff.mpr D.branch_inj)
  exact ⟨C D.coeff⁻¹,0,by rw [zero_mul,add_zero,← C_mul,inv_mul_cancel₀ D.coeff_ne,map_one]⟩

theorem equation_value {x : Plane} (hx : D.Affine x) :
    D.ordinate x^2 = D.equation.eval (D.abscissa x) := by
  rw [equation,eval_mul,eval_C,eval_prod,ordinate,mul_pow,D.ordY_sq hx,coeff,mul_assoc,
    ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [eval_sub,eval_X,eval_C,branchValue,abscissa,D.valX_line hx,
    add_sub_add_right_eq_sub,← mul_sub,← mul_assoc,div_mul_cancel₀ _ D.dil_ne]

theorem equation_f [CharP (Res v) p] : D.equation.map (frobenius (Res v) p) = D.equation := by
  let : IsAlgClosed (Res v) := closed_residue _
  apply Polynomial.funext
  intro u
  obtain ⟨w,rfl⟩ := IsAlgClosed.exists_pow_nat_eq u (Fact.out : p.Prime).pos
  obtain ⟨x,hx,rfl⟩ := D.abscissa_onto w
  rw [← frobenius_def,eval_map_apply,frobenius_def,frobenius_def,← D.abscissa_f hx,
    ← D.equation_value hx,← D.equation_value ((D.affine_f x).mpr hx),D.ordinate_f,pow_right_comm]

#print axioms equation_value
#print axioms equation_f
#print axioms equation_separable

end Normalized
end CDHDLog.HyperII.Series
