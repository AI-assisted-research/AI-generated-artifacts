import Polarization
import ModelTransfer

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
Corollary 4 and Theorem 1. The implication from polarized integral data to
the prescribed genus-two model is explicitly a hypothesis. It includes the
geometric steps of HyperII §§2,3,8 and compatibility with our point counts.
-/
noncomputable section
namespace CDHDLog.HyperII

/-- Only the odd parameters needed for the CDH–DLog application occur here.
This is the unresolved geometric input, stated in elementary coordinates. -/
def GeometricRealization : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 8100 < p → ∀ a b : ℤ, regular p a b → Odd b →
    PolarizedData p a b → CurveModel p a b

theorem geometry_iff_models : GeometricRealization ↔ ModelRealization := by
  constructor
  · intro h p inst hp a b hr hb
    obtain ⟨d⟩ := polarized hr
    exact h p hp a b hr hb d
  · exact fun h p _ hp a b hr hb _ => h p hp a b hr hb

theorem corollary4_of_geometry (h : GeometricRealization) : Corollary4 :=
  corollary4_of_regular (odd_of_points (points_of_models (geometry_iff_models.mp h)))

theorem theorem1_of_geometry (h : GeometricRealization) : Theorem1 :=
  theorem1_of_models (geometry_iff_models.mp h)

#print axioms geometry_iff_models
#print axioms corollary4_of_geometry
#print axioms theorem1_of_geometry
end CDHDLog.HyperII
