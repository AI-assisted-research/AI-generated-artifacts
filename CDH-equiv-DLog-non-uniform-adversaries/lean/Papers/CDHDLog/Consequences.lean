import GeometricTransfer
import GroupFamily
import WireAverage
import WireSingle
import Budget

/-! CDH–DLog, pp. 9–10. Both nonuniform consequences as implications
from the exact forward reduction. Application of Theorem 1 makes the
geometric premise and the Riemann hypothesis explicit. -/
noncomputable section
namespace CDHDLog.Circuits
open Compiler

theorem theorem10 : Theorem10 :=
  theorem10_of_nets (fun fw _ h => forward_net fw h) (fun _ h => reverse_net h)

/-- Once the two external inputs are supplied, the exact bounded machine
and both nonuniform consequences hold for every family as specified. -/
theorem consequences (geo : HyperII.GeometricRealization) (rh : RiemannHypothesis) :
    Forward ∧ Reverse ∧
    (∀ F, Efficient F → LogFromCDH F ∧ CDHFromLog F) ∧
    (∀ F, Canonical F →
      (∀ μ : ∀ n, Law (F n), breaks F μ cdhSuccess ↔ breaks F μ logSuccess) ∧ fixedGroup F) := by
  obtain ⟨h,r⟩ := HyperII.theorem1_of_geometry geo
  have f := h rh
  exact ⟨f,r,corollary8 f,theorem10 f⟩

#check HyperII.theorem1_of_geometry
#check corollary8
#check Power.one_query
#check Online.lemma9
#check theorem10
#check consequences
#print axioms HyperII.theorem1_of_geometry
#print axioms corollary8
#print axioms Power.one_query
#print axioms Online.lemma9
#print axioms theorem10
#print axioms consequences
end CDHDLog.Circuits
