import ThetaSums

/-! The odd ordinate and its degree-five equation. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

def piece (i j : Five) (x : Plane) :=
  D.valE (some i) (some j) x / D.valE none (some i) x
def ordY (x : Plane) := ∏ j : Five, D.piece (j+1) j x

theorem next_ne (j : Five) : j + 1 ≠ j := by decide +revert

variable {i j : Five} {x : Plane}

theorem piece_sq (hij : i ≠ j) (hx : D.Affine x) (hi : D.L i x ≠ 0) :
    D.piece i j x ^ 2 = D.valX j x := by rw [piece,div_pow,D.valX_eq hx hij hi]; rfl

theorem piece_neg (hij : i ≠ j) (x : Plane) :
    D.piece i j (-x) = - D.piece i j x := by
  have he : paritySign v (edge (some i) (some j)) = -1 := by
    change paritySign v (slot i+slot j) = _
    simp [paritySign,slot_pair hij]
  have ho : paritySign v (edge none (some i)) = 1 := by simp [paritySign]
  simp only [piece,valE,ec,D.coord_neg,he,ho,neg_neg,one_mul,neg_mul,neg_div,div_neg_eq_neg_div]

@[simp] theorem ordY_neg (x : Plane) : D.ordY (-x) = -D.ordY x := by
  rw [ordY,ordY]
  simp_rw [D.piece_neg (next_ne _),← neg_one_mul (D.piece _ _ _)]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,show Fintype.card Five = 5 by decide]
  ring

theorem ordY_eq_zero (hx : D.Affine x) (hj : D.valX j x = 0) : D.ordY x = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  have he := D.E_eq hx (next_ne j)
  rw [hj,mul_zero] at he
  rw [piece,sq_eq_zero_iff.mp he,zero_div]

theorem ordY_sq (hx : D.Affine x) : D.ordY x^2 = ∏ j, D.valX j x := by
  by_cases hn : ∃ j, D.valX j x = 0
  · obtain ⟨j,hj⟩ := hn
    rw [D.ordY_eq_zero hx hj,Finset.prod_eq_zero (Finset.mem_univ j) hj]
    norm_num
  rw [ordY,← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro j _
  apply D.piece_sq (next_ne j) hx
  exact fun h => hn ⟨_,(D.valX_zero hx _).mpr ((D.L_zero hx _).mp h)⟩

theorem ordY_zero (hx : D.Affine x) : D.ordY x = 0 ↔ x+x ∈ D.null := by
  rw [← sq_eq_zero_iff,D.ordY_sq hx,D.branch_two hx.1]
  constructor
  · intro h
    obtain ⟨j,_,hj⟩ := Finset.prod_eq_zero_iff.mp h
    exact ⟨some j,(D.valX_zero hx j).mp hj⟩
  · rintro ⟨(_|j),hj⟩
    · rw [pt_origin] at hj; exact (hx.2 hj).elim
    · exact Finset.prod_eq_zero (Finset.mem_univ j) ((D.valX_zero hx j).mpr hj)

#print axioms ordY_sq
#print axioms ordY_zero

end Normalized
end CDHDLog.HyperII.Series
