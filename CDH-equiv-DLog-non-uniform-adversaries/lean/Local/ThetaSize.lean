import ThetaComparison
import Stepanov

/-! The two elementary count bounds distinguish the order from any proper multiple. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

open PointCount
open scoped Classical

theorem fiber_size {K : Type} [Field K] (h : (2:K) ≠ 0) (x : K) :
    Nat.card (Roots x) ≤ 2 := by
  by_cases hx : x = 0
  · rw [hx,roots_zero]; decide
  by_cases hs : IsSquare x
  · rw [roots_two h hx hs]
  · rw [roots_none hs]; decide

theorem extension_bound (q : ZMod p) [Fact (¬ IsSquare q)] :
    Nat.card (Points (extend q D.model)) ≤ 2*p^2 := by
  let : Fintype (Ext q) := Fintype.ofEquiv _ (QuadraticAlgebra.equivProd q 0).symm
  have hn : (2:Ext q) ≠ 0 := by
    rw [← map_ofNat (base q) 2]
    exact (_root_.map_ne_zero _).mpr (PointCount.two_ne (by have := D.hp; omega))
  rw [points_sum]
  apply (Finset.sum_le_sum (s:=Finset.univ)
    (fun x _ => fiber_size hn ((extend q D.model).eval x))).trans
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_congr (QuadraticAlgebra.equivProd q 0),
    Fintype.card_prod,ZMod.card,smul_eq_mul,sq,mul_comm]

theorem fiber_chi (hp : 2 < p) (x : ZMod p) :
    (Nat.card (Roots x) : ℝ) = 1 + CDHDLog.chi x := by
  by_cases hx : x = 0
  · rw [hx,roots_zero]; simp [CDHDLog.chi]
  by_cases hs : IsSquare x
  · rw [roots_two (PointCount.two_ne hp) hx hs,Character.chi_square hx hs]; norm_num
  · rw [roots_none hs,Character.chi_nonsquare hs]; norm_num

theorem prime_bound (hp : 8100 < p) :
    5 * (Nat.card (Points D.model)+1) ≤ 6*p := by
  have he : (Nat.card (Points D.model) : ℝ) =
      p + ∑ x, CDHDLog.chi (D.model.eval x) := by
    rw [points_sum,Nat.cast_sum]
    simp_rw [fiber_chi (by omega : 2 < p)]
    simp [Finset.sum_add_distrib,ZMod.card]
  have hl : 90 ≤ p.sqrt := Nat.le_sqrt.mpr (by omega)
  have hh := le_trans (le_abs_self _) (Stepanov.bound D.model_squarefree
    (by rw [D.model_degree]; decide) (by omega) (by rw [D.model_degree]; omega))
  rw [D.model_degree] at hh
  have h : (8100:ℝ) < p := by exact_mod_cast hp
  have hs : 90 * Real.sqrt p ≤ p := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ p by positivity)]
  have he' : (5:ℝ)*(Nat.card (Points D.model)+1) ≤ 6*p := by
    norm_num at hh
    linarith
  exact_mod_cast he'

theorem fixed_bound (q : ZMod p) [Fact (¬ IsSquare q)] (hp : 8100 < p) :
    5 * Nat.card D.fixed < 9 * p^2 := by
  have hh := D.fixed_identity q
  have h₁ := Nat.pow_le_pow_left (D.prime_bound hp) 2
  have h₂ := D.extension_bound q
  rw [mul_pow,mul_pow] at h₁
  nlinarith

#print axioms fixed_bound

end Normalized
end CDHDLog.HyperII.Series
