import ThetaInterpolation

/-! A single affine parameter and five distinct branch values. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

def param := D.valX 0
def root (j : Five) := D.param (br c j)
def slope (j : Five) := 1-D.valX j (br c 0)

variable {x y : Plane} {i j : Five}

theorem valX_line (hx : D.Affine x) (j : Five) :
    D.valX j x = D.slope j * (D.param x-D.root j) := by
  have he := D.valX_relation (D.affine_pt j) 0 j
  rw [(D.valX_br j j).mpr rfl] at he
  rw [D.valX_relation hx 0 j,slope,param,root,param]
  linear_combination -he

theorem slope_ne (j : Five) : D.slope j ≠ 0 := by
  have he := D.valX_line D.affine_base j
  rw [D.valX_base] at he
  exact left_ne_zero_of_mul (he ▸ one_ne_zero : D.slope j * (D.param D.basePt - D.root j) ≠ 0)

theorem param_root (hx : D.Affine x) (j : Five) :
    D.param x = D.root j ↔ D.Same x (br c j) := by
  rw [← D.valX_zero hx,D.valX_line hx,mul_eq_zero,or_iff_right (D.slope_ne _),sub_eq_zero]

theorem root_inj : Function.Injective D.root := by
  intro i j h
  exact (D.same_br i j).mp ((D.param_root (D.affine_pt i) j).mp h)
@[simp] theorem root_zero : D.root 0 = 0 := (D.valX_br _ _).mpr rfl
@[simp] theorem slope_zero : D.slope 0 = 1 := by rw [slope,(D.valX_br _ _).mpr rfl,sub_zero]
theorem root_one_ne : D.root 1 ≠ 0 := fun h =>
  (by decide : (1:Five) ≠ 0) (D.root_inj (h.trans D.root_zero.symm))

theorem common_scale (hx : D.Affine x) :
    ∃ r : Res v, r ≠ 0 ∧ ∀ j, D.L j x = r * D.valX j x := by
  obtain ⟨i,_,_,hn⟩ := D.choose_line hx 0 0
  have hi : D.valX i x ≠ 0 := mt (((D.valX_zero hx i).trans (D.L_zero hx i).symm).mp) hn
  refine ⟨_,div_ne_zero hn hi,fun j => ?_⟩
  rw [div_mul_eq_mul_div,eq_div_iff hi]
  by_cases he : j = i
  · rw [he]
  · exact D.L_cross hx he

theorem param_scale (hx : D.Affine x) :
    ∃ r : Res v, r ≠ 0 ∧ D.L 0 x = r * D.param x ∧
      D.L 1 x = r * D.slope 1 * (D.param x-D.root 1) ∧
      D.E 0 1 x = r * D.slope 1 * D.param x * (D.param x-D.root 1) := by
  obtain ⟨r,hr,h⟩ := D.common_scale hx
  refine ⟨r,hr,h 0,?_,?_⟩
  · rw [h,D.valX_line hx,mul_assoc]
  · rw [D.E_eq hx (by decide),h,D.valX_line hx 1,param]; ring

#print axioms param_scale

end Normalized
end CDHDLog.HyperII.Series
