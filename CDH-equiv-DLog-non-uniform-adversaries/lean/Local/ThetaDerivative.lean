import ThetaContinuity

/-! The divided difference of a line section vanishes along every secant and tangent. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

def derivA (t : Res v) : Dual v :=
  (-(D.L 0 (br c 1))⁻¹) • ev v (br c 1) +
  (-D.slope 1 / D.L 1 (br c 0)) • ev v (br c 0) +
  (-D.slope 1 * (t-D.root 1) / D.E 0 1 0) • ev v 0

def derivB : Dual v := (-D.slope 1 / D.E 0 1 0) • ev v 0

theorem derivA_eq (t : Res v) (z : Plane) :
    D.derivA t (D.K z) = D.linA z + D.slope 1 * D.linB z +
      D.slope 1 * (t-D.root 1) * D.linC z := by
  simp only [derivA,linA,linB,linC,ev,LinearMap.add_apply,LinearMap.smul_apply,
    LinearMap.proj_apply,smul_eq_mul,D.k_swap z,div_eq_mul_inv]
  ring

theorem derivB_eq (z : Plane) : D.derivB (D.K z) = D.slope 1 * D.linC z := by
  simp only [derivB,linC,ev,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul,
    D.k_swap z,div_eq_mul_inv]
  ring

theorem conic_sub (t u : Res v) (z : Plane) :
    D.conic u z - D.conic t z = (u-t)*(D.derivA t (D.K z) + u * D.derivB (D.K z)) := by
  rw [conic,conic,D.derivA_eq,D.derivB_eq]
  ring

variable {x y z : Plane}
theorem sum_hit (hy : D.Cut y) (x : Plane) : D.K x (x+y) = 0 := by
  rw [K,show x-(x+y) = -y by abel,D.th_neg,show D.th y=0 from hy,neg_zero,mul_zero]
theorem sub_hit (hy : D.Cut y) (x : Plane) : D.K x (x-y) = 0 := by
  rw [K,sub_sub_cancel,show D.th y=0 from hy,mul_zero]

theorem secant_value (hx : D.Affine x) (hy : D.Affine y) (hne : D.param y ≠ D.param x)
    (hu : D.K x z = 0) (hv : D.K y z = 0) :
    D.derivA (D.param x) (D.K z) + D.param y * D.derivB (D.K z) = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  rw [mul_zero,← D.conic_sub,D.conic_zero hy hv,D.conic_zero hx hu,sub_zero]

theorem tangent_value (hx : D.Affine x) :
    D.derivA (D.param x) (D.K (x+x)) + D.param x * D.derivB (D.K (x+x)) = 0 := by
  apply D.diagonal_polar hx
  · rw [D.derivA_eq,linA,linB,linC,D.k_cut (D.affine_pt _).1,D.k_cut (D.affine_pt _).1,
      D.k_self]; simp
  · rw [D.derivB_eq,linC,D.k_self]; simp
  intro y hy hn
  exact ⟨D.secant_value hx hy hn (D.sum_hit hy.1 x) (by rw [add_comm]; exact D.sum_hit hx.1 y),
    D.secant_value hx hy hn (D.sub_hit hy.1 x) (by rw [← neg_sub y x,D.k_neg']; exact D.sub_hit hx.1 y)⟩

#print axioms tangent_value

theorem affine_double (hx : D.Cut x) (h : x+x ∉ D.null) : D.Affine x :=
  ⟨hx,fun he => h (D.null.add_mem he he)⟩

theorem double_out (hx : D.Affine x) (h : x+x ∉ D.null) : ¬ D.Cut (x+x) := by
  intro hc
  have he := D.tangent_value hx
  have hv := D.conic_zero hx (D.sum_hit hx.1 x)
  rw [D.derivA_eq,D.derivB_eq,(D.linC_zero _).mpr hc] at he
  rw [conic,(D.linC_zero _).mpr hc] at hv
  have hb : D.linB (x+x) = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (D.slope_ne 1) D.root_one_ne)
    rw [mul_zero]
    linear_combination D.param x * he - hv
  have ha := (D.lin_nonzero h hc).resolve_right (not_not.mpr hb)
  exact ha (by simpa [hb] using he)

theorem tangent (hx : D.Cut x) (h : x+x ∉ D.null) (hy : D.Cut y)
    (hu : D.K y (x+x) = 0) : D.Same x y := by
  have ax := D.affine_double hx h
  have hc := D.double_out ax h
  have ay : D.Affine y := ⟨hy,mt (D.hit_origin hu) hc⟩
  apply D.same_of_param ax ay
  by_contra hn
  have he := D.secant_value ax ay (Ne.symm hn) (D.sum_hit hx x) hu
  have ht := D.tangent_value ax
  apply mul_ne_zero (sub_ne_zero.mpr hn)
    (mul_ne_zero (D.slope_ne 1) (mt (D.linC_zero _).mp hc))
  rw [← D.derivB_eq]
  linear_combination ht-he

#print axioms tangent

end Normalized
end CDHDLog.HyperII.Series
