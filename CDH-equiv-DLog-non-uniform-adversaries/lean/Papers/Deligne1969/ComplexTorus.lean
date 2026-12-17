import ComplexQuotient

/-! The period quotient is a compact connected complex analytic
abelian Lie group. The covering homomorphism is holomorphic. -/
noncomputable section
namespace CDHDLog.HyperII.Period
open scoped Manifold ContDiff Topology
open Filter

variable {p : ℕ} [Fact p.Prime] {a b : ℤ} (c : CMRoots p a b)

theorem projection : ContMDiff 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) ω (project c) := by
  intro z
  apply contMDiffAt_iff_target.mpr
  refine ⟨(covering c).continuous.continuousAt,?_⟩
  let e := chartAt Plane (project c z)
  have he := chart_mem_atlas Plane (project c z)
  have hh := translate c e he z (mem_chart_source _ _)
  have hd : ContDiffAt ℂ ω (fun w => e (project c w)) z :=
    (contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq hh
  exact hd.contMDiffAt

theorem invChart (x : Torus c) : ⇑(extChartAt 𝓘(ℂ, Plane) x).symm = project c :=
  section_eq c _ (chart_mem_atlas _ _)

theorem holomorphic {f : Torus c → Torus c}
    (h : ContMDiff 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) ω (f ∘ project c)) :
    ContMDiff 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) ω f := by
  intro x
  rw [contMDiffAt_iff_source,invChart]
  exact (h _).contMDiffWithinAt

instance torusLie : LieAddGroup 𝓘(ℂ, Plane) ω (Torus c) where
  contMDiff_neg := by
    apply holomorphic c
    rw [show (fun x : Torus c => -x) ∘ project c = (project c) ∘ (fun z => -z)
      by funext z; simp]
    exact (projection c).comp contDiff_neg.contMDiff
  contMDiff_add := by
    intro x
    rw [contMDiffAt_iff_source]
    have hi : ⇑(extChartAt (𝓘(ℂ, Plane).prod 𝓘(ℂ, Plane)) x).symm =
        fun z => (project c z.1,project c z.2) := by
      funext z
      exact Prod.ext (congrFun (invChart c x.1) z.1) (congrFun (invChart c x.2) z.2)
    rw [hi]
    have hh : ContMDiff 𝓘(ℂ, Plane × Plane) 𝓘(ℂ, Plane) ω
        (fun z : Plane × Plane => project c z.1 + project c z.2) := by
      simp only [← map_add]
      exact (projection c).comp (contDiff_fst.add contDiff_snd).contMDiff
    exact (hh _).contMDiffWithinAt

#print axioms torusLie
end CDHDLog.HyperII.Period
