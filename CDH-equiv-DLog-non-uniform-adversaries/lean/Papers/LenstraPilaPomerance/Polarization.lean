import PoweredMatrix
import CMElement

/-!
HyperII.pdf (7b3c324be30901f6aea32087c9a8a842d175bba3fbce4c5926a5f7f71875fdd0)
§§7–8. The rank-four integral data used for the existence part of
Proposition 8.2, specialized to the principal ideal with β = 1.
All clauses are about matrices, fields, norms and polynomial roots.
-/
noncomputable section
namespace CDHDLog.HyperII
open CDHDLog.HyperII.Lattice Matrix Polynomial

structure PolarizedData (p : ℕ) [Fact p.Prime] (a b : ℤ) where
  f : M
  v : M
  l : M
  cm : CMRoots p a b
  characteristic : f.charpoly = quartic p a b
  simplePowers : ∀ n : ℕ, 0 < n → Irreducible ((f^n).charpoly.map (algebraMap ℤ ℚ))
  factorization : f.charpoly.map (algebraMap ℤ Qbar) =
    (X-C cm.x)*(X-C cm.y)*(X-C cm.u)*(X-C cm.v)
  lengths : ‖(cm.x:ℂ)‖ = Real.sqrt p ∧ ‖(cm.y:ℂ)‖ = Real.sqrt p ∧
    ‖(cm.u:ℂ)‖ = Real.sqrt p ∧ ‖(cm.v:ℂ)‖ = Real.sqrt p
  relation : f*v = p • (1:M)
  skew : lᵀ = -l
  principal : l.det = 1
  compatible : l*f = vᵀ*l
  first : positiveAt f v a cm.x cm.y
  second : positiveAt f v a cm.u cm.v
  symmetry : ((positiveElement f v a)ᵀ*l)ᵀ = (positiveElement f v a)ᵀ*l
  definite : ∀ z : Fin 4 → ℝ, z ≠ 0 →
    0 < z ⬝ᵥ ((((positiveElement f v a)ᵀ*l).map (Int.cast : ℤ → ℝ)) *ᵥ z)

theorem polarized {p : ℕ} [Fact p.Prime] {a b : ℤ} (hr : regular p a b) :
    Nonempty (PolarizedData p a b) := by
  obtain ⟨c⟩ := cm_roots hr
  have he := Lattice.charpoly p a b
  obtain ⟨h₁,h₂⟩ := selected c
  obtain ⟨hx,hu⟩ := c.orientation
  exact ⟨{
    f := F p a b
    v := V p a b
    l := L a
    cm := c
    characteristic := he
    simplePowers := powered c _ he
    factorization := by rw [he,c.split]
    lengths := c.lengths
    relation := product p a b
    skew := alternating a
    principal := unimodular a
    compatible := duality p a b
    first := positiveAt_of_embedding h₁ hx
    second := positiveAt_of_embedding h₂ hu
    symmetry := by rw [trace_matrix,symmetric]
    definite := positive c }⟩

#print axioms polarized
end CDHDLog.HyperII
