import ThetaFixed
import PointChange
import PointIdentity

/-! Counting the reduced group by rational symmetric pairs on the descended quintic. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

open PointCount

theorem fixed_identity (q : ZMod p) [hq : Fact (¬ IsSquare q)] :
    (Nat.card (Points D.model)+1)^2 + (Nat.card (Points (extend q D.model))+1) =
      2 * Nat.card D.fixed + 2*p := by
  let : Fintype (Ext q) := Fintype.ofEquiv _ (QuadraticAlgebra.equivProd q 0).symm
  have : Finite (Theta.Fix D.fr) := Finite.of_equiv _ D.rational
  have : Finite (Theta.Fix (D.fr ∘ D.fr)) := Finite.of_equiv _ (D.quadratic q)
  have : Finite (Theta.Fix (D.sums.bar ∘ D.fr)) := Finite.of_equiv _ (D.twisted hq.out)
  have : Finite (Theta.Fix D.F) := D.finite_fixed q
  have he := D.sums.symmetric D.odd_fixed D.equivariant D.fr_commute
  change _ = Nat.card (Theta.Fix D.fr) + Nat.card (Theta.Fix (D.reflect ∘ D.fr)) +
    2 * Nat.card D.fixed at he
  rw [← Nat.card_congr D.rational,← Nat.card_congr (D.twisted hq.out),
    ← Nat.card_congr (D.quadratic q),Theta.twist_sum (by have := D.hp; omega) hq.out,
    Theta.card_chart,Theta.card_chart] at he
  have hn := quintic_count (RingHom.id _) D.model_degree
  rw [Polynomial.map_id] at hn
  rw [hn,extend,quintic_count (base q) D.model_degree]
  unfold extend at he
  omega

theorem fixed_reduced (q : ZMod p) [Fact (¬ IsSquare q)] :
    Nat.card (Reduced D.model) = Nat.card D.fixed := by
  have ht := point_identity q D.model (by have := D.hp; omega) D.model_squarefree
  rw [D.fixed_identity q] at ht
  omega

#print axioms fixed_identity
#print axioms fixed_reduced

end Normalized
end CDHDLog.HyperII.Series
