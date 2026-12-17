import ThetaPolarize

/-! Polynomial extension of the secant identities to the diagonal. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

open Polynomial

def conicPoly (z : Plane) : (Res v)[X] := X * C (D.linA z) +
  C (D.slope 1) * (X-C (D.root 1)) * C (D.linB z) +
  C (D.slope 1) * X * (X-C (D.root 1)) * C (D.linC z)

theorem conic_eval (z : Plane) (u : Res v) : (D.conicPoly z).eval u = D.conic u z := by
  simp only [conicPoly,conic,eval_add,eval_mul,eval_C,eval_X,eval_sub]

def pathPoly (x : Plane) (t : T2) :=
  D.conicPoly (x+node c t) * D.conicPoly (x-node c t)

variable {x y : Plane}

theorem sample_path (x : Plane) (hy : D.Affine y) :
    ∃ r : Res v, r ≠ 0 ∧ D.samples x y = r • fun t => (D.pathPoly x t).eval (D.param y) := by
  obtain ⟨r,hr,h⟩ := D.k_conic hy
  refine ⟨_,pow_ne_zero 2 hr,funext fun t => ?_⟩
  rw [samples,D.k_swap _ y,D.k_swap _ y,h,h,Pi.smul_apply,smul_eq_mul,pathPoly,eval_mul,
    D.conic_eval,D.conic_eval]
  ring

theorem sample_extend (hx : D.Affine x) (U V : (T2 → Res v) →ₗ[Res v] Res v)
    (h : ∀ y, D.Affine y → D.param y ≠ D.param x →
      U (D.samples x y) + D.param y * V (D.samples x y) = 0) :
    U (D.samples x x) + D.param x * V (D.samples x x) = 0 := by
  let : IsAlgClosed (Res v) := closed_residue _
  obtain ⟨r,_,he⟩ := D.sample_path x hx
  rw [he,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_left_comm (D.param x),← mul_add]
  apply mul_eq_zero_of_right
  apply extend_linear
  intro u hu
  obtain ⟨y,hy,rfl⟩ := D.param_onto u
  obtain ⟨s,hs,hf⟩ := D.sample_path x hy
  have hh := h y hy hu
  rw [hf,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_left_comm (D.param y),← mul_add] at hh
  exact (mul_eq_zero.mp hh).resolve_left hs

theorem diagonal_polar (hx : D.Affine x) (A B : Dual v)
    (ha : A (D.K 0) = 0) (hb : B (D.K 0) = 0)
    (h : ∀ y, D.Affine y → D.param y ≠ D.param x →
      A (D.K (x+y)) + D.param y * B (D.K (x+y)) = 0 ∧
      A (D.K (x-y)) + D.param y * B (D.K (x-y)) = 0) :
    A (D.K (x+x)) + D.param x * B (D.K (x+x)) = 0 := by
  obtain ⟨w,hw⟩ := D.k_some 0
  obtain ⟨U,hu⟩ := D.addition_polar A (ev v (node c w))
  obtain ⟨V,hv⟩ := D.addition_polar B (ev v (node c w))
  have he := D.sample_extend hx U V fun y hy hn => by
    obtain ⟨h₁,h₂⟩ := h y hy hn
    rw [hu,hv]
    linear_combination ev v (node c w) (D.K (x-y)) * h₁ + ev v (node c w) (D.K (x+y)) * h₂
  rw [hu,hv,sub_self,ha,hb,zero_mul,add_zero,add_zero,
    ← mul_assoc,← add_mul] at he
  exact (mul_eq_zero.mp he).resolve_right hw

#print axioms diagonal_polar

end Normalized
end CDHDLog.HyperII.Series
