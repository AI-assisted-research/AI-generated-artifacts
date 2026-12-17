import ThetaLines

/-! Signs for products of two coordinates with fixed total characteristic. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

structure Apart (i j k l : Label) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  il : i ≠ l
  jk : j ≠ k
  jl : j ≠ l
  kl : k ≠ l

variable {i j k l : Label}
theorem Apart.cross (h : Apart i j k l) : Apart i k j l :=
  ⟨h.ik,h.ij,h.il,h.jk.symm,h.kl,h.jl⟩
theorem Apart.switch (h : Apart i j k l) : Apart k l i j :=
  ⟨h.kl,h.ik.symm,h.jk.symm,h.il.symm,h.jl.symm,h.ij⟩
theorem Apart.flip (h : Apart i j k l) : Apart j i k l :=
  ⟨h.ij.symm,h.jk,h.jl,h.ik,h.il,h.kl⟩
theorem Apart.last (h : Apart i j k l) : Apart i j l k :=
  ⟨h.ij,h.il,h.ik,h.jl,h.jk,h.kl.symm⟩

theorem Apart.nonzero (h : Apart i j k l) : edge i j + edge k l ≠ 0 := by
  intro he
  rw [add_eq_zero_iff_eq_neg,CharTwo.neg_eq] at he
  have hh := (edge_incidence k l i h.kl).mpr ⟨h.ik,h.il⟩
  rw [← he,edge_incidence i j i h.ij] at hh
  exact hh.1 rfl

theorem Apart.orthogonal (h : Apart i j k l) :
    alt 1 (edge i j+edge k l) (edge i j) = 0 := by
  have H : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      alt 1 (edge i j+edge k l) (edge i j) = 0 := by decide
  exact H i j k l h.ij h.ik h.il h.jk h.jl h.kl

theorem other_parity : ∀ d : T2, d ≠ 0 → ∃ r s u : T2,
    alt 1 d r ≠ 0 ∧ alt 1 d s ≠ 0 ∧ color (u+r) = 1 ∧ color (u+(d+r)) = 1 ∧
      ¬ (color (u+s) = 1 ∧ color (u+(d+s)) = 1) := by decide

def pairAt (d t : T2) (x : Plane) := D.coord t x * D.coord (d+t) x

theorem pairAt_node (d t u : T2) : D.pairAt d t (node c u) ≠ 0 ↔
    color (u+t) = 1 ∧ color (u+(d+t)) = 1 := by rw [pairAt,mul_ne_zero_iff,D.coord_node,D.coord_node]

theorem pairAt_some (d t : T2) : ∃ x, D.pairAt d t x ≠ 0 := by
  obtain ⟨u,hu,hu'⟩ := even_cover d
  refine ⟨node c (u+t),(D.pairAt_node _ _ _).mpr ?_⟩
  rw [add_assoc,add_add_add_comm u t d,CharTwo.add_self_eq_zero,add_zero,add_zero,add_comm]
  exact ⟨hu,hu'⟩

theorem pairAt_neg (d t : T2) (x : Plane) :
    D.pairAt d t (-x) = paritySign v d * eta v d t * D.pairAt d t x := by
  rw [pairAt,D.coord_neg,D.coord_neg,paritySign_add v c D.seed.ord.ha,pairAt]
  linear_combination paritySign v d * eta v d t * D.coord t x * D.coord (d+t) x *
    paritySign_sq v t

#print axioms other_parity

end Normalized
end CDHDLog.HyperII.Series
