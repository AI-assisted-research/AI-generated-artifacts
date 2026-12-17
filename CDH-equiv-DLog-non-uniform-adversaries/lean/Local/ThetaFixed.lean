import ThetaRational

/-! Finiteness and odd order of the subgroup fixed by Frobenius. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

def fixed : AddSubgroup D.A where
  carrier := {x | D.F x = x}
  zero_mem' := map_zero D.F
  add_mem' := fun {x y} hx hy => (map_add D.F x y).trans (congrArg₂ (· + ·) hx hy)
  neg_mem' := fun {x} hx => (map_neg D.F x).trans (congrArg Neg.neg hx)

theorem fr_infinity : D.fr D.infinity = D.infinity := by
  simp [fr,infinity,(Fact.out : p.Prime).ne_zero]

theorem fixed_onto : Function.Surjective (D.sums.toFixed D.equivariant) := by
  intro g
  by_cases hg : g.val = 0
  · refine ⟨⟨(D.infinity,D.infinity,false),D.fr_infinity,D.fr_infinity⟩,Subtype.ext ?_⟩
    change D.u D.infinity + D.u D.infinity = g.val
    rw [D.u_infty,zero_add,hg]
  obtain ⟨x,y,h⟩ := D.sums.onto g.val hg
  have hn : g.val ≠ -g.val := fun he => hg (D.F_two g.property he)
  have he : D.sums.add (D.fr x) (D.fr y) = D.sums.add x y := by
    rw [D.equivariant,h,g.property]
  rcases D.sums.unique _ _ _ _ (by rw [he,h]; exact hn) he with h'|h'
  · exact ⟨⟨(x,y,false),h'⟩,Subtype.ext h⟩
  · exact ⟨⟨(x,y,true),h'⟩,Subtype.ext h⟩

theorem finite_fixed (q : ZMod p) [Fact (¬ IsSquare q)] : Finite (Theta.Fix D.F) := by
  let : Fintype (PointCount.Ext q) := Fintype.ofEquiv _ (QuadraticAlgebra.equivProd q 0).symm
  have : Finite (Theta.Fix D.fr) := Finite.of_equiv _ D.rational
  have : Finite (Theta.Fix (D.fr ∘ D.fr)) := Finite.of_equiv _ (D.quadratic q)
  have : Finite (Theta.Pair D.fr) := Finite.of_equiv _ (Theta.partition _).symm
  exact Finite.of_surjective _ D.fixed_onto

theorem odd_fixed [Finite (Theta.Fix D.F)] : Odd (Nat.card (Theta.Fix D.F)) := by
  have : Finite D.fixed := (inferInstance : Finite (Theta.Fix D.F))
  change Odd (Nat.card D.fixed)
  by_contra hn
  obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card' 2
    (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hn))
  have ht : (2:ℕ) • x = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq hx)
  rw [two_nsmul] at ht
  have he : x = 0 := Subtype.ext (D.F_two x.property
    (eq_neg_of_add_eq_zero_left (congrArg Subtype.val ht)))
  rw [he,addOrderOf_zero] at hx
  contradiction

#print axioms finite_fixed
#print axioms odd_fixed

end Normalized
end CDHDLog.HyperII.Series
