import PeriodAction

/-! The two commuting operators on the complex torus are analytic,
and their composite is multiplication by p. -/
noncomputable section
namespace CDHDLog.HyperII.Period
open Matrix CDHDLog.HyperII.Lattice
open scoped Manifold ContDiff ComplexConjugate

variable {p : ℕ} [Fact p.Prime] {a b : ℤ} (c : CMRoots p a b)

theorem point_add (z w : Integers) : point c (z+w) = point c z + point c w := by
  unfold point
  rw [← map_add]
  simp [Pi.add_def]

theorem point_sub (z w : Integers) : point c (z-w) = point c z - point c w := by
  unfold point
  rw [← map_sub]
  simp [Pi.sub_def]

theorem point_injective : Function.Injective (point c) := by
  intro z w e
  have hh := (periods c).injective e
  funext i
  exact Int.cast_injective (congrFun hh i : (z i : ℝ) = w i)

def descend (U : Plane →ₗ[ℂ] Plane) (m : M)
    (h : ∀ z, U (point c z) = point c (m *ᵥ z)) : Torus c →+ Torus c :=
  QuotientAddGroup.map (lattice c).toAddSubgroup (lattice c).toAddSubgroup U.toAddMonoidHom (by
    intro w hw
    obtain ⟨z,rfl⟩ := (mem c w).mp hw
    exact (mem c _).mpr ⟨_,(h z).symm⟩)

theorem descend_analytic (U : Plane →ₗ[ℂ] Plane) (m : M)
    (h : ∀ z, U (point c z) = point c (m *ᵥ z)) :
    ContMDiff 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) ω (descend c U m h) := by
  apply holomorphic c
  exact (projection c).comp U.toContinuousLinearMap.contDiff.contMDiff

def π := descend c (frob c) (F p a b) (fun z => (on_periods c z).1)
def πbar := descend c (versch c) (V p a b) (fun z => (on_periods c z).2)

theorem project_frob (w : Plane) : π c (project c w) = project c (frob c w) := rfl
theorem project_versch (w : Plane) : πbar c (project c w) = project c (versch c w) := rfl

theorem commuting (w : Torus c) : π c (πbar c w) = p • w ∧ πbar c (π c w) = p • w := by
  obtain ⟨z,rfl⟩ := onto c w
  rw [project_versch,project_frob,project_frob,project_versch,← map_nsmul]
  have h := c.complex
  have hh : frob c (versch c z) = p • z := by
    apply Prod.ext
    · change (c.x:ℂ) * (conj (c.x:ℂ)*z.1) = p • z.1
      rw [← mul_assoc,h.xy,nsmul_eq_mul]
    · change (c.u:ℂ) * (conj (c.u:ℂ)*z.2) = p • z.2
      rw [← mul_assoc,h.uv,nsmul_eq_mul]
  have he : versch c (frob c z) = frob c (versch c z) := by
    apply Prod.ext <;> simp [frob,versch,mul_left_comm]
  rw [he,hh]
  exact ⟨rfl,rfl⟩

#print axioms commuting
end CDHDLog.HyperII.Period
