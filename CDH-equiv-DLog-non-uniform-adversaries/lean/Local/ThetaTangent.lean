import ThetaConic

/-! Intersecting with the tangent over an arbitrary parameter proves surjectivity. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

theorem conic_cut (a b d : Res v) :
    ∃ x, D.Cut x ∧ a * D.L 0 x + b * D.L 1 x + d * D.E 0 1 x = 0 := by
  let s := chord c none (some 0)
  let t := chord c none (some 1)
  let w := chord c (some 0) (some 1)
  obtain ⟨x,hx,h⟩ := D.cut ![s,t,w] ![a/D.K D.basePt s,b/D.K D.basePt t,d/D.K D.basePt w]
  simp [Fin.sum_univ_three,D.k_swap s x,D.k_swap t x,D.k_swap w x] at h
  refine ⟨x,hx,?_⟩
  rw [L,L,E,D.lin_eq,D.lin_eq,D.lin_eq]
  change a * (D.K x s / D.K D.basePt s) + b * (D.K x t / D.K D.basePt t) +
    d * (D.K x w / D.K D.basePt w) = 0
  linear_combination -h

theorem affine_cut (a b d : Res v) (hd : d ≠ 0) :
    ∃ x, D.Affine x ∧ a * D.L 0 x + b * D.L 1 x + d * D.E 0 1 x = 0 := by
  obtain ⟨x,hx,h⟩ := D.conic_cut a b d
  refine ⟨x,⟨hx,fun hz => ?_⟩,h⟩
  obtain ⟨r,hr,he⟩ := D.same_lin (D.mem_null.mp hz)
  have hl (i : Five) : D.L i x = 0 := (he none (some i)).trans (by rw [← L,D.L_origin,mul_zero])
  have hu : D.E 0 1 x = r * D.E 0 1 0 := he (some 0) (some 1)
  rw [hl,hl,mul_zero,mul_zero,zero_add,zero_add,hu] at h
  exact mul_ne_zero hd (mul_ne_zero hr (D.E_origin (by decide))) h

theorem param_onto (u : Res v) : ∃ x, D.Affine x ∧ D.param x = u := by
  obtain ⟨x,hx,h⟩ := D.affine_cut (D.slope 1 * (D.root 1-u)^2) (-(u^2))
    (D.root 1) D.root_one_ne
  obtain ⟨r,hr,h₀,h₁,h₂⟩ := D.param_scale hx
  rw [h₀,h₁,h₂] at h
  refine ⟨x,hx,sub_eq_zero.mp (sq_eq_zero_iff.mp ?_)⟩
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hr (D.slope_ne 1)) D.root_one_ne)
  rw [mul_zero]
  linear_combination h

#print axioms param_onto

end Normalized
end CDHDLog.HyperII.Series
