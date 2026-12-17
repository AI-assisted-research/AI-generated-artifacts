import ThetaOrdinate

/-! The ordinate descends to the quotient and separates the two signs. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

theorem slot_sum : (∑ i : Five, slot i) = 0 := by decide

theorem eta_slots (v : Valuation ℂ Γ) (s : T2) : ∏ i : Five, eta v s (slot i) = 1 := by
  have h (u : Finset Five) : ∏ i ∈ u, eta v s (slot i) = eta v s (∑ i ∈ u, slot i) := by
    induction u using Finset.induction_on with
    | empty => rw [Finset.prod_empty,Finset.sum_empty,eta_swap,eta_zero]
    | insert i u hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,eta_add']
  rw [h,slot_sum,eta_swap,eta_zero]

variable {x y z : Plane}

theorem piece_translate (x : Plane) (hz : z ∈ D.null) :
    ∃ s, ∀ i j, D.piece i j (x+z) = eta v s (slot j) * D.piece i j x := by
  obtain ⟨k,hk,h⟩ := D.g_factor hz x
  obtain ⟨s,hs⟩ := D.delta_node hz
  refine ⟨s,fun i j => ?_⟩
  have he (m n : Label) : D.valE m n (x+z) = k * eta v s (edge m n) * D.valE m n x := by
    rw [valE,ec,coord,h,hs,mul_div_assoc]; rfl
  rw [piece,he,he,edge_none,edge,eta_add',mark_some,mark_some,
    show k * (eta v s (slot i) * eta v s (slot j)) * D.valE (some i) (some j) x =
      (k * eta v s (slot i)) * (eta v s (slot j) * D.valE (some i) (some j) x) by ring,
    mul_div_mul_left _ _ (mul_ne_zero hk (eta_ne _ _ _)),mul_div_assoc]; rfl

theorem ordY_translate (x : Plane) (hz : z ∈ D.null) : D.ordY (x+z) = D.ordY x := by
  obtain ⟨s,h⟩ := D.piece_translate x hz
  simp only [ordY,h,Finset.prod_mul_distrib,eta_slots,one_mul]

theorem ordY_eq (h : D.πq x = D.πq y) : D.ordY x = D.ordY y := by
  rw [D.πq_eq] at h
  simpa using D.ordY_translate y h

theorem separate (hx : D.Affine x) (hy : D.Affine y)
    (ht : D.param x = D.param y) (hu : D.ordY x = D.ordY y) : D.πq x = D.πq y := by
  rcases (D.πq_same _ _).mp (D.same_of_param hx hy ht) with hh|hh
  · exact hh
  have he := D.ordY_eq (y:=-y) (by rwa [map_neg] : D.πq x = D.πq (-y))
  rw [D.ordY_neg,← hu,eq_neg_iff_add_eq_zero,← two_mul] at he
  have hv := (D.ordY_zero hx).mp ((mul_eq_zero.mp he).resolve_left D.two_ne)
  rw [← D.πq_zero,map_add,← eq_neg_iff_add_eq_zero] at hv
  exact (neg_injective (hv.symm.trans hh))

#print axioms separate

end Normalized
end CDHDLog.HyperII.Series
