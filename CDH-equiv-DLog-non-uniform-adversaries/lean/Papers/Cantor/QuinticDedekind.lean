import IdealBasis

/-! The affine ring of a squarefree quintic over an odd prime field is
Dedekind. The proof uses the polynomial basis and conjugate ideal product,
then applies Mathlib's invertibility characterization. -/
noncomputable section
namespace CDHDLog.Divisor
open Polynomial FractionalIdeal
open scoped nonZeroDivisors
variable {p : ℕ} [Fact p.Prime] {f : Pol p}

theorem principal_multiple (hp : 2 < p) (hf : f.natDegree = 5) (hs : Squarefree f)
    {I : Ideal (Coord f)} (hi : I ≠ ⊥) :
    ∃ (J : Ideal (Coord f)) (x : Coord f), x ≠ 0 ∧ I*J = line x := by
  obtain ⟨b,u,v,hb,hu,hd,rfl⟩ := basis hf hi
  refine ⟨pairId f u (-v),embed f (b*u),embed_ne (mul_ne_zero hb hu.ne_zero),?_⟩
  rw [mul_assoc,norm_id hp hs hd,map_mul,line_mul]

theorem dedekind (hp : 2 < p) (hf : f.natDegree = 5) (hs : Squarefree f) :
    IsDedekindDomain (Coord f) := by
  let := domain hf
  let A := Coord f
  apply (isDedekindDomain_iff_mul_inv_cancel (K := FractionRing A)).mpr
  intro I hI
  rw [FractionalIdeal.mul_inv_cancel_iff_isUnit,← FractionalIdeal.isUnit_num]
  have hnum : I.num ≠ 0 :=
    mem_nonZeroDivisors_iff_ne_zero.mp (ClassGroup.integralRep_mem_nonZeroDivisors hI)
  obtain ⟨J,x,hx,he⟩ := principal_multiple hp hf hs hnum
  let K := FractionRing A
  have ha : algebraMap A K x ≠ 0 := by
    intro h
    exact hx (IsFractionRing.injective A K (h.trans (map_zero _).symm))
  apply isUnit_of_mul_isUnit_left (y := (J : FractionalIdeal A⁰ K))
  rw [← coeIdeal_mul,he,line,coeIdeal_span_singleton,← FractionalIdeal.mul_inv_cancel_iff_isUnit]
  exact spanSingleton_mul_inv K ha

#print axioms dedekind
end CDHDLog.Divisor
