import Reciprocal

/-! Transport of the two point counts. This argument works after every
field embedding into a finite field, including the quadratic extension. -/
noncomputable section
namespace CDHDLog.PointCount
open Polynomial Finset
variable {p : ℕ} [Fact p.Prime] {f : Pol p} {K : Type} [Field K]

theorem scale_roots (w x : K) (hx : x ≠ 0) :
    Nat.card (Roots w) = Nat.card (Roots (w*x^6)) := by
  let e : Roots w ≃ Roots (w*x^6) := {
    toFun := fun ⟨y,h⟩ => ⟨y*x^3,by rw [mul_pow,h,← pow_mul]⟩
    invFun := fun ⟨z,h⟩ => ⟨z/x^3,by rw [div_pow,h,← pow_mul,mul_div_cancel_right₀ _ (pow_ne_zero _ hx)]⟩
    left_inv := by intro z; apply Subtype.ext; exact mul_div_cancel_right₀ _ (pow_ne_zero _ hx)
    right_inv := by intro z; apply Subtype.ext; exact div_mul_cancel₀ _ (pow_ne_zero _ hx) }
  exact Nat.card_congr e

variable [Fintype K] (i : ZMod p →+* K)

theorem shift_count (hf : f.natDegree = 6) (a : ZMod p) :
    projective ((f.comp (X+C a)).map i) = projective (f.map i) := by
  have he : (f.comp (X+C a)).coeff 6 = f.coeff 6 := by
    have hg : (f.comp (X+C a)).natDegree = 6 := by rw [natDegree_comp,natDegree_X_add_C,hf,mul_one]
    have h := leadingCoeff_comp (p:=f) (show (X+C a).natDegree ≠ 0 by simp)
    simpa [leadingCoeff_X_add_C,show (f.comp (X+C a)).leadingCoeff =
      (f.comp (X+C a)).coeff 6 by rw [leadingCoeff,hg],
      show f.leadingCoeff = f.coeff 6 by rw [leadingCoeff,hf]] using h
  rw [projective,projective,coeff_map,coeff_map,he,add_left_inj,points_sum,points_sum]
  have h := Equiv.sum_comp (Equiv.addRight (i a)) (fun x => Nat.card (Roots ((f.map i).eval x)))
  simpa [Polynomial.map_comp,eval_comp] using h

theorem reverse_count (hf : f.natDegree = 6) (h : f.eval 0 = 0) :
    Nat.card (Points (f.reverse.map i))+1 = projective (f.map i) := by
  classical
  let F := fun x => Nat.card (Roots ((f.reverse.map i).eval x))
  let G := fun x => Nat.card (Roots ((f.map i).eval x))
  have he (x : K) (hx : x ≠ 0) : F x⁻¹ = G x := by
    let := invertibleOfNonzero hx
    have hv := eval₂_reverse_mul_pow i x f
    rw [invOf_eq_inv,hf,← eval_map,← eval_map] at hv
    unfold F G
    rw [← hv]
    exact scale_roots _ x hx
  have h₀ : F 0 = Nat.card (Roots ((f.map i).coeff 6)) := by
    unfold F
    rw [← coeff_zero_eq_eval_zero,coeff_map,coeff_zero_reverse,leadingCoeff,hf,coeff_map]
  have hg : G 0 = 1 := by
    unfold G
    rw [← coeff_zero_eq_eval_zero,coeff_map,coeff_zero_eq_eval_zero,h,map_zero,roots_zero]
  have ht := Equiv.sum_comp (Equiv.inv K) F
  rw [projective,points_sum,points_sum]
  change (∑ x, F x)+1 = (∑ x, G x)+_
  rw [← ht,← sum_erase_add _ _ (mem_univ (0 : K)),← sum_erase_add _ G (mem_univ (0 : K))]
  change (∑ x ∈ univ.erase 0, F x⁻¹) + F (0:K)⁻¹ + 1 = _
  rw [sum_congr (rfl : (univ.erase (0 : K)) = _) (fun x hx => he x (mem_erase.mp hx).1)]
  simp [h₀,hg,add_right_comm]

omit [Fintype K] in
theorem quintic_count (hf : f.natDegree = 5) :
    Nat.card (Points (f.map i))+1 = projective (f.map i) := by
  rw [projective,coeff_map,coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < 6),
    map_zero,roots_zero]

#print axioms reverse_count
end CDHDLog.PointCount
