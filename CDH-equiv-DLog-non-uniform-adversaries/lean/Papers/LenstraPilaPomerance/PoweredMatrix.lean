import CMRoots
import CMMatrix

/-! No positive power of the Frobenius matrix acquires a proper rational
factor in its characteristic polynomial. Use the degree of the minimal
polynomial of a single eigenvalue. -/
noncomputable section
namespace CDHDLog.HyperII.Lattice
open Polynomial

theorem powered {p : ℕ} [Fact p.Prime] {a b : ℤ} (c : CMRoots p a b)
    (f : M) (he : f.charpoly = quartic p a b) (n : ℕ) (hn : 0 < n) :
    Irreducible ((f^n).charpoly.map (algebraMap ℤ ℚ)) := by
  let i := (algebraMap ℚ Qbar).comp (algebraMap ℤ ℚ)
  have heval (g : M) (x : Qbar) :
      Module.End.HasEigenvalue (Matrix.toLin' (g.map i)) x ↔
        aeval x (g.charpoly.map (algebraMap ℤ ℚ)) = 0 := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,Matrix.charpoly_toLin',
      Matrix.charpoly_map,IsRoot,← eval_map_algebraMap,Polynomial.map_map]
  have hx := (heval f c.x).mpr (by rw [he,c.simple,minpoly.aeval])
  have hy := hx.pow n
  rw [← Matrix.toLin'_pow,← Matrix.map_pow] at hy
  have hd := minpoly.dvd ℚ _ ((heval _ _).mp hy)
  have hint : IsIntegral ℚ (c.x^n) := Algebra.IsIntegral.isIntegral _
  rw [eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
    ((f^n).charpoly_monic.map (algebraMap ℤ ℚ)) hd (natDegree_map_le.trans (by simp [c.powers n hn]))]
  exact minpoly.irreducible hint

#print axioms powered
end CDHDLog.HyperII.Lattice
