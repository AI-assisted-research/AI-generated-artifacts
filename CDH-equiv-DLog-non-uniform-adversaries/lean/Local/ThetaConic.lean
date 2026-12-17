import ThetaParameter

/-! The Kummer image of the divisor is a nonsingular plane conic. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

def linA (z : Plane) := D.K (br c 1) z / D.L 0 (br c 1)
def linB (z : Plane) := D.K (br c 0) z / D.L 1 (br c 0)
def linC (z : Plane) := D.K 0 z / D.E 0 1 0

def conic (t : Res v) (z : Plane) := t * D.linA z +
  D.slope 1 * (t-D.root 1) * D.linB z + D.slope 1 * t * (t-D.root 1) * D.linC z

variable {x y : Plane}

theorem k_expand (hx : D.Cut x) (z : Plane) :
    D.K x z = D.L 0 x * D.linA z + D.L 1 x * D.linB z + D.E 0 1 x * D.linC z := by
  have hn : (0:Five) ≠ 1 := by decide
  obtain ⟨r,s,t,h,he⟩ := D.interpolate hx hn
  have hl (i : Five) : D.L i x = r*D.L i 0 + s*D.L i (br c 0) + t*D.L i (br c 1) :=
    he none (some i)
  have he' : D.E 0 1 x = r*D.E 0 1 0 + s*D.E 0 1 (br c 0) + t*D.E 0 1 (br c 1) :=
    he (some 0) (some 1)
  rw [h,hl,hl,he',D.L_origin,D.L_origin,(D.L_br _ _).mpr rfl,(D.L_br _ _).mpr rfl,
    D.E_br hn,D.E_br' hn,linA,linB,linC]
  simp only [mul_zero,add_zero,zero_add,mul_assoc,mul_div_cancel₀ _ (D.L_br_ne hn),
    mul_div_cancel₀ _ (D.L_br_ne hn.symm),mul_div_cancel₀ _ (D.E_origin hn)]
  ring

theorem k_conic (hx : D.Affine x) : ∃ r : Res v, r ≠ 0 ∧
    ∀ z, D.K x z = r * D.conic (D.param x) z := by
  obtain ⟨r,hr,h₀,h₁,h₂⟩ := D.param_scale hx
  refine ⟨r,hr,fun z => ?_⟩
  rw [D.k_expand hx.1,h₀,h₁,h₂,conic]
  ring

theorem same_of_param (hx : D.Affine x) (hy : D.Affine y) (h : D.param x = D.param y) :
    D.Same x y := by
  obtain ⟨r,hr,he⟩ := D.k_conic hx
  obtain ⟨s,hs,hf⟩ := D.k_conic hy
  exact ⟨_,div_ne_zero hr hs,fun z => by rw [he,h,hf,← mul_assoc,div_mul_cancel₀ _ hs]⟩

theorem same_lin (h : D.Same x y) : ∃ r : Res v, r ≠ 0 ∧
    ∀ i j, D.lin i j x = r * D.lin i j y := by
  obtain ⟨r,hr,he⟩ := h
  exact ⟨r,hr,fun i j => by rw [D.lin_eq,D.lin_eq,he,mul_div_assoc]⟩

theorem param_same (hx : D.Affine x) (hy : D.Affine y) (h : D.Same x y) :
    D.param x = D.param y := by
  obtain ⟨i,hi,_,hn⟩ := D.choose_line hx 0 0
  obtain ⟨r,hr,he⟩ := D.same_lin h
  have hl : D.L i x = r * D.L i y := he none (some i)
  have hh : D.E i 0 x = r * D.E i 0 y := he (some i) (some 0)
  rw [param,D.valX_eq hx hi hn,D.valX_eq hy hi,hh,hl,mul_div_mul_left _ _ hr]
  exact right_ne_zero_of_mul (hl ▸ hn : r * D.L i y ≠ 0)

#print axioms k_conic
#print axioms param_same

end Normalized
end CDHDLog.HyperII.Series
