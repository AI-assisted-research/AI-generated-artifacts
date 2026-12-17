import ThetaPrimeModel

/-! The geometric points of the quintic are precisely the reduced divisor. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

open scoped Classical
variable {x y : Plane}

theorem point_eq (hx : D.Affine x) (hy : D.Affine y) :
    D.pointOf x hx = D.pointOf y hy ↔ D.πq x = D.πq y := by
  rw [Subtype.ext_iff]
  change (some (D.abscissa x),D.ordinate x) = (some (D.abscissa y),D.ordinate y) ↔ _
  rw [Prod.mk.injEq,Option.some.injEq,abscissa,abscissa,add_left_inj,mul_right_inj' D.dil_ne,
    ordinate,ordinate,mul_right_inj' D.stretch_ne]
  exact ⟨fun h => D.separate hx hy h.1 h.2,fun h =>
    ⟨D.param_same hx hy ((D.πq_same _ _).mpr (.inl h)),D.ordY_eq h⟩⟩

theorem affine_neg (hx : D.Affine x) : D.Affine (-x) := by simpa [Affine] using hx

theorem point_neg (hx : D.Affine x) :
    D.pointOf (-x) (D.affine_neg hx) = D.reflect (D.pointOf x hx) := by
  have he := D.param_same (D.affine_neg hx) hx (D.same_neg x)
  exact Subtype.ext (Prod.ext (by simp [pointOf,reflect,abscissa,he]) (D.ordinate_neg _))

theorem point_f (hx : D.Affine x) :
    D.pointOf (frob c x) ((D.affine_f x).mpr hx) = D.fr (D.pointOf x hx) :=
  Subtype.ext (Prod.ext (congrArg some (D.abscissa_f hx)) (D.ordinate_f _))

theorem point_ne (hx : D.Affine x) : D.pointOf x hx ≠ D.infinity := by
  simp [pointOf,infinity]

theorem points (z : D.Curve) : z = D.infinity ∨ ∃ x hx, z = D.pointOf x hx := by
  obtain ⟨⟨(_|u),w⟩,h⟩ := z
  · have hw : w = 0 := by simpa [Theta.sectionValue,D.at_infinity] using h
    subst w; exact .inl rfl
  · obtain ⟨x,hx,rfl⟩ := D.abscissa_onto u
    have hh : w^2 = D.ordinate x^2 := by rw [D.equation_value hx]; simpa [Theta.sectionValue] using h
    right
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with he|he
    · exact ⟨x,hx,Subtype.ext (Prod.ext rfl he)⟩
    · exact ⟨-x,D.affine_neg hx,by rw [D.point_neg hx]; exact Subtype.ext (Prod.ext rfl he)⟩

def place (x : Plane) (hx : D.Cut x) : D.Curve :=
  if h : x ∈ D.null then D.infinity else D.pointOf x ⟨hx,h⟩

theorem place_affine (hx : D.Affine x) : D.place x hx.1 = D.pointOf x hx := dite_eq_right hx.2
theorem place_null (hx : D.Cut x) (h : x ∈ D.null) : D.place x hx = D.infinity := dite_eq_left h

theorem place_eq (hx : D.Cut x) (hy : D.Cut y) :
    D.place x hx = D.place y hy ↔ D.πq x = D.πq y := by
  by_cases hu : x ∈ D.null
  · rw [D.place_null hx hu,(D.πq_zero _).mpr hu,eq_comm (a:=(0:D.A)),D.πq_zero]
    by_cases hv : y ∈ D.null
    · rw [D.place_null hy hv]; simp [hv]
    · rw [D.place_affine ⟨hy,hv⟩]
      exact iff_of_false (Ne.symm (D.point_ne _)) hv
  · rw [D.place_affine ⟨hx,hu⟩]
    by_cases hv : y ∈ D.null
    · rw [D.place_null hy hv,(D.πq_zero _).mpr hv,D.πq_zero]
      exact iff_of_false (D.point_ne _) hu
    · rw [D.place_affine ⟨hy,hv⟩]
      exact D.point_eq _ _

#print axioms points
#print axioms place_eq

end Normalized
end CDHDLog.HyperII.Series
