import ThetaPlaces

/-! Embedding the geometric curve in the reduced group with its sum map. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

theorem place_onto (z : D.Curve) : ∃ x hx, D.place x hx = z := by
  rcases D.points z with rfl|⟨x,hx,rfl⟩
  · exact ⟨0,D.cut_zero,D.place_null _ D.null.zero_mem⟩
  · exact ⟨x,hx.1,D.place_affine hx⟩

def u (z : D.Curve) := D.πq (D.place_onto z).choose

theorem u_place {x : Plane} (hx : D.Cut x) : D.u (D.place x hx) = D.πq x := by
  obtain ⟨hy,h⟩ := (D.place_onto (D.place x hx)).choose_spec
  exact (D.place_eq hy hx).mp h
theorem u_inj : Function.Injective D.u := by
  intro z w
  obtain ⟨x,hx,rfl⟩ := D.place_onto z
  obtain ⟨y,hy,rfl⟩ := D.place_onto w
  rw [D.u_place,D.u_place,D.place_eq]
  exact id
theorem u_image (z : D.Curve) : D.Image (D.u z) := by
  obtain ⟨x,hx,rfl⟩ := D.place_onto z
  rw [D.u_place,D.image_iff]; exact hx
theorem image_u {x : D.A} (h : D.Image x) : ∃ z, D.u z = x := by
  obtain ⟨y,hy,rfl⟩ := h
  exact ⟨_,D.u_place hy⟩

@[simp] theorem u_infty : D.u D.infinity = 0 := by
  have he := D.u_place D.cut_zero
  rwa [D.place_null _ D.null.zero_mem,map_zero] at he

theorem u_point {x : Plane} (hx : D.Affine x) : D.u (D.pointOf x hx) = D.πq x := by
  rw [← D.place_affine hx,D.u_place]

theorem u_neg (z : D.Curve) : D.u (D.reflect z) = -D.u z := by
  rcases D.points z with rfl|⟨x,hx,rfl⟩
  · rw [show D.reflect D.infinity = D.infinity by simp [reflect,infinity],D.u_infty,neg_zero]
  · rw [← D.point_neg hx,D.u_point,D.u_point,map_neg]

theorem u_f (z : D.Curve) : D.u (D.fr z) = D.F (D.u z) := by
  rcases D.points z with rfl|⟨x,hx,rfl⟩
  · rw [show D.fr D.infinity = D.infinity by simp [fr,infinity,(Fact.out : p.Prime).ne_zero],
      D.u_infty,map_zero]
  · rw [← D.point_f hx,D.u_point,D.u_point,D.F_eq]

def sums : Theta.SumMap D.Curve D.A where
  add x y := D.u x + D.u y
  bar := D.reflect
  invol := D.reflect_twice
  comm _ _ := add_comm _ _
  zero x y := by rw [add_comm,add_eq_zero_iff_eq_neg,← D.u_neg,D.u_inj.eq_iff]
  onto g _ := by
    obtain ⟨x,y,hx,hy,he⟩ := D.sum_image g
    obtain ⟨z,rfl⟩ := D.image_u hx
    obtain ⟨w,rfl⟩ := D.image_u hy
    exact ⟨z,w,he⟩
  unique x y z w h e := by
    simpa only [D.u_inj.eq_iff] using D.image_unique
      (D.u_image x) (D.u_image y) (D.u_image z) (D.u_image w) h e

theorem equivariant : D.sums.Equivariant D.fr D.F := by
  intro x y
  change D.u (D.fr x) + D.u (D.fr y) = D.F (D.u x+D.u y)
  rw [D.u_f,D.u_f,map_add]

#print axioms equivariant

end Normalized
end CDHDLog.HyperII.Series
