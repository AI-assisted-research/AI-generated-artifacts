import RiemannForm

/-! Compact analytic manifold structure on ℂ²/Λ. Every analytic chart
is chosen as a local section of the covering by the complex plane pair.
Coordinate changes are locally translations by elements of Λ. -/
noncomputable section
namespace CDHDLog.HyperII.Period
open scoped Manifold ContDiff Topology
open Filter

variable {p : ℕ} [Fact p.Prime] {a b : ℤ} (c : CMRoots p a b)

abbrev Torus := Plane ⧸ (lattice c).toAddSubgroup
def project : Plane →+ Torus c := QuotientAddGroup.mk' _

theorem onto : Function.Surjective (project c) := QuotientAddGroup.mk'_surjective _

theorem covering : IsCoveringMap (project c) := by
  let : DiscreteTopology (lattice c).toAddSubgroup := inferInstanceAs (DiscreteTopology (lattice c))
  exact ((lattice c).toAddSubgroup.isAddQuotientCoveringMap_of_comm
    DiscreteTopology.isDiscrete).isCoveringMap

theorem project_eq_zero (w : Plane) : project c w = 0 ↔ w ∈ lattice c :=
  QuotientAddGroup.eq_zero_iff _

instance : CompactSpace (Torus c) := by
  have hh := IsZLattice.isCompact_range_of_periodic (lattice c) (project c) (covering c).continuous
    (fun z w hw => by rw [map_add,(project_eq_zero c w).mpr hw,add_zero])
  rw [(onto c).range_eq] at hh
  exact ⟨hh⟩

instance : T2Space (Torus c) := by
  let : DiscreteTopology (lattice c).toAddSubgroup := inferInstanceAs (DiscreteTopology (lattice c))
  let : IsClosed ((lattice c).toAddSubgroup : Set Plane) :=
    AddSubgroup.isClosed_of_discreteTopology
  infer_instance

instance : ConnectedSpace (Torus c) := (onto c).connectedSpace (covering c).continuous

def chart (x : Torus c) :=
  (covering c).isLocalHomeomorph.localInverseAt ((onto c) x).choose

theorem chart_source (x : Torus c) : x ∈ (chart c x).source := by
  have h := (covering c).isLocalHomeomorph.apply_self_mem_localInverseAt_source
    (x:=((onto c) x).choose)
  rwa [((onto c) x).choose_spec] at h

instance : ChartedSpace Plane (Torus c) where
  atlas := {e | ⇑e.symm = project c}
  chartAt := chart c
  mem_chart_source := chart_source c
  chart_mem_atlas _ := (covering c).isLocalHomeomorph.localInverseAt_symm _

theorem section_eq (e : OpenPartialHomeomorph (Torus c) Plane)
    (he : e ∈ atlas Plane (Torus c)) : ⇑e.symm = project c := he

theorem translate (e : OpenPartialHomeomorph (Torus c) Plane)
    (he : e ∈ atlas Plane (Torus c)) (z : Plane) (hz : project c z ∈ e.source) :
    (fun w => e (project c w)) =ᶠ[𝓝 z] (fun w => w + (e (project c z) - z)) := by
  have h0 := section_eq c e he
  have h : Tendsto (fun w => w + (e (project c z) - z)) (𝓝 z) (𝓝 (e (project c z))) := by
    simpa using ((continuousAt_id (x:=z)).add_const (e (project c z) - z)).tendsto
  filter_upwards [h.eventually (e.open_target.eventually_mem (e.map_source hz))] with w hw
  have hp : project c (e (project c z)) = project c z := by simpa only [h0] using e.left_inv hz
  have hh := e.right_inv hw
  rw [h0,map_add,map_sub,hp,sub_self,add_zero] at hh
  exact hh

instance : IsManifold 𝓘(ℂ, Plane) ω (Torus c) := by
  apply isManifold_of_contDiffOn
  intro e e' he he' z hz
  have h : e.symm z ∈ e'.source := hz.1.2
  rw [section_eq c e he] at h
  have ht := translate c e' he' z h
  have hd : ContDiffAt ℂ ω (fun w => e' (project c w)) z :=
    (contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq ht
  change ContDiffWithinAt ℂ ω (fun w => e' (e.symm w)) _ z
  rw [section_eq c e he]
  exact hd.contDiffWithinAt

#print axioms covering
example : IsManifold 𝓘(ℂ, Plane) ω (Torus c) := inferInstance
end CDHDLog.HyperII.Period
