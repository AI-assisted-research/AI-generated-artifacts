import ThetaAffine

/-! The ratios defining the five affine coordinates are independent of auxiliary indices. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

variable {i j k : Five} {x : Plane}

theorem E_cross (hx : D.Cut x) (hij : i ≠ j) (hkj : k ≠ j) :
    D.L k x * D.E i j x = D.L i x * D.E k j x := by
  by_cases h : k = i
  · rw [h]
  exact D.lin_cross (i:=none) (j:=some k) (k:=some i) (l:=some j)
    ⟨by simp,by simp,by simp,mt Option.some.inj h,mt Option.some.inj hkj,mt Option.some.inj hij⟩ hx

theorem affine_exists (x : Plane) (j : Five) :
    ∃ r : Res v, D.Affine x → ∀ i, i ≠ j → D.E i j x = D.L i x * r := by
  by_cases hx : D.Affine x
  · obtain ⟨k,hk,_,hn⟩ := D.choose_line hx j j
    refine ⟨D.E k j x / D.L k x,fun _ i hij => ?_⟩
    rw [← mul_div_assoc,eq_div_iff hn,mul_comm,D.E_cross hx.1 hij hk]
  · exact ⟨0,fun h => (hx h).elim⟩

def valX (j : Five) (x : Plane) := (D.affine_exists x j).choose

theorem E_eq (hx : D.Affine x) (hij : i ≠ j) : D.E i j x = D.L i x * D.valX j x :=
  (D.affine_exists x j).choose_spec hx i hij
theorem valX_eq (hx : D.Affine x) (hij : i ≠ j) (hn : D.L i x ≠ 0) :
    D.valX j x = D.E i j x / D.L i x := by rw [D.E_eq hx hij,mul_div_cancel_left₀ _ hn]

theorem valX_zero (hx : D.Affine x) (j : Five) :
    D.valX j x = 0 ↔ D.Same x (br c j) := by
  obtain ⟨i,hij,_,hn⟩ := D.choose_line hx j j
  have he := D.E_zero hx.1 hij
  rw [D.E_eq hx hij,mul_eq_zero,or_iff_right hn,
    or_iff_right (mt (D.L_zero hx _).mpr hn)] at he
  exact he

@[simp] theorem valX_br (i j : Five) : D.valX i (br c j) = 0 ↔ j = i := by
  rw [D.valX_zero (D.affine_pt _),D.same_br]
@[simp] theorem valX_base (j : Five) : D.valX j D.basePt = 1 := by
  obtain ⟨i,hij,_,hn⟩ := D.choose_line D.affine_base j j
  rw [D.valX_eq D.affine_base hij hn,D.E_base hij,D.L_base,div_one]

theorem L_cross (hx : D.Affine x) (hij : i ≠ j) :
    D.L i x * D.valX j x = D.L j x * D.valX i x := by
  rw [← D.E_eq hx hij,← D.E_eq hx hij.symm,D.E_swap]

#print axioms valX_zero

end Normalized
end CDHDLog.HyperII.Series
