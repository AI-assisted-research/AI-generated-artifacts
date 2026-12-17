import ThetaGeneric

/-! Normalized linear forms for the branch chords. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

def basePt := D.generic.choose
theorem generic_base : D.Generic D.basePt := D.generic.choose_spec

def valE (i j : Label) (x : Plane) := D.ec i j x / D.ec i j D.basePt
def lin (i j : Label) (x : Plane) := D.valE i j x ^ 2

variable {i j k l : Label} {x : Plane}

theorem valE_swap (i j : Label) (x : Plane) : D.valE i j x = D.valE j i x := by
  rw [valE,D.ec_swap,D.ec_swap _ _ D.basePt]; rfl

theorem lin_swap (i j : Label) (x : Plane) : D.lin i j x = D.lin j i x := by
  rw [lin,D.valE_swap]; rfl

theorem valE_base (hij : i ≠ j) : D.valE i j D.basePt = 1 :=
  div_self (D.generic_base.ne hij)
theorem lin_base (hij : i ≠ j) : D.lin i j D.basePt = 1 := by rw [lin,D.valE_base hij,one_pow]

theorem valE_zero (hij : i ≠ j) (hx : D.Cut x) :
    D.valE i j x = 0 ↔ D.Same x (pt c i) ∨ D.Same x (pt c j) := by
  simp [valE,D.generic_base.ne hij,D.chord_meet hij hx]

theorem lin_zero (hij : i ≠ j) (hx : D.Cut x) :
    D.lin i j x = 0 ↔ D.Same x (pt c i) ∨ D.Same x (pt c j) := by
  rw [lin,sq_eq_zero_iff,D.valE_zero hij hx]

theorem lin_pt (hij : i ≠ j) (k : Label) :
    D.lin i j (pt c k) ≠ 0 ↔ k ≠ i ∧ k ≠ j := by
  simp [lin,valE,D.ec_pt hij,D.generic_base.ne hij]

theorem base_ne (hij : i ≠ j) : D.K D.basePt (chord c i j) ≠ 0 :=
  mt (D.ec_zero _ _ _).mpr (D.generic_base.ne hij)

theorem lin_eq (i j : Label) (x : Plane) :
    D.lin i j x = D.K x (chord c i j) / D.K D.basePt (chord c i j) := by
  rw [lin,valE,div_pow,chord,D.coord_sq,D.coord_sq,mul_div_mul_left _ _ (paritySign_ne _ _)]
  rfl

theorem valE_cross (h : Apart i j k l) (hx : D.Cut x) :
    D.valE i j x * D.valE k l x = D.valE i k x * D.valE j l x := by
  obtain ⟨r,hr,he⟩ := D.proportions h
  unfold valE
  rw [div_mul_div_comm,div_mul_div_comm,he _ hx,he _ D.generic_base.1,
    mul_div_mul_left _ _ hr]

theorem lin_cross (h : Apart i j k l) (hx : D.Cut x) :
    D.lin i j x * D.lin k l x = D.lin i k x * D.lin j l x := by
  unfold lin
  rw [← mul_pow,← mul_pow,D.valE_cross h hx]

#print axioms lin_cross

end Normalized
end CDHDLog.HyperII.Series
