import ThetaDerivative

/-! The reduced group, its Frobenius and its symmetric divisor. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

abbrev A := Plane ⧸ D.null
def πq : Plane →+ D.A := QuotientAddGroup.mk' D.null

theorem πq_onto : Function.Surjective D.πq := QuotientAddGroup.mk'_surjective _
theorem πq_eq (x y : Plane) : D.πq x = D.πq y ↔ x-y ∈ D.null := QuotientAddGroup.eq_iff_sub_mem
theorem πq_zero (x : Plane) : D.πq x = 0 ↔ x ∈ D.null := QuotientAddGroup.eq_zero_iff x
theorem πq_same (x y : Plane) : D.Same x y ↔ D.πq x = D.πq y ∨ D.πq x = -D.πq y := by
  rw [D.same_iff,← D.πq_eq,← D.πq_zero,map_add,eq_neg_iff_add_eq_zero]

def F : D.A →+ D.A :=
  QuotientAddGroup.map D.null D.null (frob c).toAddMonoidHom (fun _ hx => D.null_f hx)

theorem F_eq (x : Plane) : D.F (D.πq x) = D.πq (frob c x) := rfl
theorem F_two {x : D.A} (h : D.F x = x) (ht : x = -x) : x = 0 := by
  obtain ⟨z,rfl⟩ := D.πq_onto x
  rw [D.F_eq,D.πq_eq] at h
  rw [eq_neg_iff_add_eq_zero,← map_add,D.πq_zero] at ht
  exact (D.πq_zero _).mpr (D.two_fixed ht h)

def Image (u : D.A) := ∃ x, D.Cut x ∧ D.πq x = u
@[simp] theorem image_zero : D.Image 0 := ⟨0,D.cut_zero,map_zero _⟩
theorem image_iff (x : Plane) : D.Image (D.πq x) ↔ D.Cut x := by
  constructor
  · rintro ⟨t,ht,he⟩
    exact ((D.πq_same t x).mpr (.inl he)).cut.mp ht
  · exact fun h => ⟨x,h,rfl⟩

theorem sum_image (u : D.A) : ∃ x y, D.Image x ∧ D.Image y ∧ x+y = u := by
  obtain ⟨z,rfl⟩ := D.πq_onto u
  obtain ⟨x,hx,hz⟩ := D.meet z
  exact ⟨_,_,⟨x+z,hz,rfl⟩,⟨-x,D.cut_neg.mpr hx,rfl⟩,by simp⟩

theorem image_hit {x z : Plane} (h : D.Image (D.πq z-D.πq x)) : D.K x z = 0 := by
  rw [← map_sub,D.image_iff] at h
  rw [K,← neg_sub z x,D.th_neg,show D.th (z-x) = 0 from h,neg_zero,mul_zero]

#print axioms F_two
#print axioms sum_image

end Normalized
end CDHDLog.HyperII.Series
