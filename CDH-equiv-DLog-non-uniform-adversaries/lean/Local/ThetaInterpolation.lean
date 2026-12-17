import ThetaRatios

/-! Linear interpolation in the plane of the divisor. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

variable {i j k : Five} {x : Plane}

theorem interpolate (hx : D.Cut x) (hij : i ≠ j) :
    ∃ r s t : Res v,
      (∀ w, D.K x w = r * D.K 0 w + s * D.K (br c i) w + t * D.K (br c j) w) ∧
      (∀ m n, D.lin m n x =
        r * D.lin m n 0 + s * D.lin m n (br c i) + t * D.lin m n (br c j)) := by
  obtain ⟨r,s,t,h⟩ := D.branch_span (i:=none) (j:=some i) (k:=some j)
    (by simp) (by simp) (mt Option.some.inj hij) hx
  simp only [pt_origin] at h
  refine ⟨r,s,t,h,fun m n => ?_⟩
  rw [D.lin_eq,D.lin_eq,D.lin_eq,D.lin_eq,h,br,br]
  ring

theorem interpolate_E (hx : D.Cut x) (hij : i ≠ j) (hik : i ≠ k) :
    ∃ r : Res v, D.E i j x = r * D.E i j 0 ∧
      D.E i k x = r * D.E i k 0 + D.L i x * D.valX k (br c j) := by
  obtain ⟨r,s,t,_,h⟩ := D.interpolate hx hij
  have he (m n : Five) : D.E m n x = r*D.E m n 0+s*D.E m n (br c i)+t*D.E m n (br c j) :=
    h (some m) (some n)
  have hl : D.L i x = r*D.L i 0+s*D.L i (br c i)+t*D.L i (br c j) := h none (some i)
  rw [D.L_origin,(D.L_br _ _).mpr rfl,mul_zero,mul_zero,zero_add,zero_add] at hl
  refine ⟨r,?_,?_⟩
  · rw [he,D.E_br hij,D.E_br' hij]; ring
  · rw [he,D.E_br hik,D.E_eq (D.affine_pt _) hik,hl]; ring

theorem E_relation (hx : D.Cut x) (hij : i ≠ j) (hik : i ≠ k) :
    D.E i k x = D.E i j x * (1-D.valX k (br c j)) + D.L i x * D.valX k (br c j) := by
  obtain ⟨r,h,h'⟩ := D.interpolate_E hx hij hik
  obtain ⟨u,he,he'⟩ := D.interpolate_E D.affine_base.1 hij hik
  rw [D.E_base hij] at he
  rw [D.E_base hik,D.L_base,one_mul] at he'
  have hu : u ≠ 0 := left_ne_zero_of_mul (he ▸ one_ne_zero : u * D.E i j 0 ≠ 0)
  rw [h,h']
  apply mul_left_cancel₀ hu
  linear_combination r*(1-D.valX k (br c j))*he - r*he'

theorem valX_relation (hx : D.Affine x) (j k : Five) :
    D.valX k x = D.valX j x * (1-D.valX k (br c j)) + D.valX k (br c j) := by
  obtain ⟨i,hij,hik,hn⟩ := D.choose_line hx j k
  apply mul_left_cancel₀ hn
  rw [mul_add,← mul_assoc,← D.E_eq hx hij,← D.E_eq hx hik]
  exact D.E_relation hx.1 hij hik

#print axioms valX_relation

end Normalized
end CDHDLog.HyperII.Series
