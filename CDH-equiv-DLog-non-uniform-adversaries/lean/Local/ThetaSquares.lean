import ThetaConstants

/-! Squared Kummer evaluations on the sixteen nodes. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

theorem chi_mid_four (l m : Lat) :
    chi v c (mid c l) (mid c m)^4 = chi v c (lat c l) (lat c m) := by
  rw [← mid_plus,← mid_plus,chi_add,chi_add']
  ring

theorem th_four_period (l m : Lat) :
    D.th (mid c l + lat c m)^4 = D.th (mid c l)^4 := by
  have hh : chi v c (mid c l) (lat c m)^4 = 1 := by
    have hu := chi_lat_sq v c l m
    rw [← mid_plus,chi_add] at hu
    rwa [show chi v c (mid c l) (lat c m)^4 =
      (chi v c (mid c l) (lat c m)*chi v c (mid c l) (lat c m))^2 by ring]
  rw [D.th_period,mul_pow,mul_pow,hh,show sg v a m^4 = (sg v a m^2)^2 by ring,sg_sq]
  simp

theorem square_nodes (u t : T2) :
    D.K (node c u) (node c t)^2 = paritySign v u * paritySign v t * D.fourth (u+t) := by
  obtain ⟨l,hl⟩ := node_sum c u t
  rw [node,node,D.g_sq,g,mul_pow,sg_sq,one_mul,← pow_mul,show 2*2=4 by decide,mul_pow,
    chi_mid_four,chi_eta v c D.seed.ord.ha,parity_lift,parity_lift,eta_swap]
  unfold node at hl
  rw [hl,D.th_four_period,fourth,paritySign_add v c D.seed.ord.ha]
  unfold node
  linear_combination - (paritySign v t ^ 2 * eta v u t * D.th (mid c (lift2 (u+t)))^4) *
    paritySign_sq v u - eta v u t * D.th (mid c (lift2 (u+t)))^4 * paritySign_sq v t

def wave (v : Valuation ℂ Γ) (r : T2) (u : T2) := eta v r u * paritySign v u

theorem square_transform :
    ∃ j : Res v, j ≠ 0 ∧ ∀ r t, ∑ u, wave v r u * D.K (node c u) (node c t)^2 =
      (j * D.fourth r) * wave v r t := by
  obtain ⟨j,hj,h⟩ := D.fourth_transform
  refine ⟨j,hj,fun r t => ?_⟩
  have hh := Equiv.sum_comp (Equiv.addRight t) fun u => eta v r u * D.fourth u
  rw [← h,← hh,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  rw [D.square_nodes,show Equiv.addRight t u = u+t by rfl,eta_add']
  unfold wave
  linear_combination eta v r u * paritySign v t * D.fourth (u+t) * paritySign_sq v u -
    eta v r u * paritySign v t * D.fourth (u+t) * eta_sq v r t

#print axioms square_transform

end Normalized
end CDHDLog.HyperII.Series
