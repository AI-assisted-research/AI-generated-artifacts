import PolynomialCode

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5.1. Static long division on uniformly bounded polynomials. On an input
with degree d denominator, the i-th quotient coefficient only depends on
higher quotient coefficients, computed recursively from a public bound.
-/
noncomputable section
namespace CDHDLog.Machine
open Polynomial Finset Finset.HasAntidiagonal
variable {n : ℕ}

namespace PolyCode

private theorem quotient_step {p : ℕ} [Fact p.Prime] (A B : Pol p)
    (d i : ℕ) (hd : B.natDegree = d) :
    (A / B).coeff i = (A.coeff (d+i) -
      ∑ j ∈ (antidiagonal (d+i)).erase (d,i), B.coeff j.1 * (A/B).coeff j.2) / B.coeff d := by
  by_cases hn : B = 0
  · simp [hn]
  have hb : B.coeff d ≠ 0 := by rw [← hd,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hn
  have hm : (A%B).coeff (d+i) = 0 := by
    apply coeff_eq_zero_of_degree_lt
    apply (degree_mod_lt A hn).trans_le
    rw [degree_eq_natDegree hn,hd]
    exact WithBot.coe_le_coe.mpr (Nat.le_add_right _ _)
  have he := congrArg (fun z : Pol p => z.coeff (d+i)) (EuclideanDomain.div_add_mod A B)
  simp only [coeff_add,hm,add_zero,coeff_mul] at he
  rw [← he, eq_div_iff hb, mul_comm, eq_sub_iff_add_eq, add_comm]
  exact sum_erase_add _ _ (mem_antidiagonal.mpr rfl)

private theorem coeff_program {P Q : PolyFamily n} (hp : PolyCode P) (hq : PolyCode Q)
    (d m i : ℕ) (hi : ∀ s, (P s).natDegree < i+m) :
    ∃ V : Scalar n, ScalarCode V ∧
      ∀ s, (Q s).natDegree = d → V s = ((P s)/(Q s)).coeff i := by
  induction m generalizing i with
  | zero =>
    refine ⟨_,ScalarCode.zero,fun s _ => ?_⟩
    exact (coeff_eq_zero_of_natDegree_lt
      ((natDegree_le_of_degree_le ((degree_div_le _ _).trans degree_le_natDegree)).trans_lt (hi s))).symm
  | succ m ih =>
    let J := (antidiagonal (d+i)).erase (d,i)
    have each (j : ℕ × ℕ) (hj : j ∈ J) :
        ∃ V : Scalar n, ScalarCode V ∧ ∀ s, (Q s).natDegree = d →
          V s = (Q s).coeff j.1 * (P s / Q s).coeff j.2 := by
      obtain ⟨hne,hmem⟩ := mem_erase.mp hj
      have hsum : j.1+j.2 = d+i := mem_antidiagonal.mp hmem
      by_cases hlt : d < j.1
      · refine ⟨_,ScalarCode.zero,fun s hs => ?_⟩
        rw [coeff_eq_zero_of_natDegree_lt (hs.trans_lt hlt),zero_mul]
      have hgt : i < j.2 := by
        by_contra!
        exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
      obtain ⟨W,hw,he⟩ := ih j.2 (fun s => (hi s).trans_le (by omega))
      refine ⟨_,(hq.coeff j.1).mul hw,fun s hs => ?_⟩
      exact congrArg ((Q s).coeff j.1 * ·) (he s hs)
    choose! V hv he using each
    refine ⟨_,((hp.coeff (d+i)).sub (ScalarCode.sum J V hv)).div (hq.coeff d),?_⟩
    intro s hs
    rw [quotient_step _ _ d i hs]
    rw [sum_congr (s₂ := J) rfl (fun j hj => he j hj s hs)]

/-- Division by zero returns zero as in Mathlib. For a nonzero denominator
the leading coefficient is found by equality tests, then inverted. -/
theorem div {P Q : PolyFamily n} (hp : PolyCode P) (hq : PolyCode Q) :
    PolyCode (fun s => P s / Q s) := by
  obtain ⟨N,hN⟩ := hp.bound
  refine ⟨⟨N,fun s => (natDegree_le_of_degree_le ((degree_div_le _ _).trans degree_le_natDegree)).trans (hN s)⟩,?_⟩
  intro i
  apply hq.by_degree
  intro d
  exact coeff_program hp hq d (N+1) i (fun s => (hN s).trans_lt (by omega))

theorem mod {P Q : PolyFamily n} (hp : PolyCode P) (hq : PolyCode Q) :
    PolyCode (fun s => P s % Q s) :=
  (hp.sub (hq.mul (hp.div hq))).congr (fun _ => (EuclideanDomain.mod_eq_sub_mul_div _ _).symm)

#print axioms div
#print axioms mod
end PolyCode
end CDHDLog.Machine
