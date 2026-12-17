import WittOrientation

/-! The period lattice of the chosen CM type for the order ℤ[π,p/π].
The two rows are the evaluations in the two complex embeddings singled
out by the Witt valuation. -/
noncomputable section
namespace CDHDLog.HyperII.Period
open Module

abbrev Plane := ℂ × ℂ
abbrev Space := Fin 4 → ℝ
abbrev Integers := Fin 4 → ℤ

def component (x : ℂ) (z : Space) :=
  let t := 2*x.re
  ((z 0 + t*z 1 : ℝ):ℂ) + x*((z 2+t*z 3 : ℝ):ℂ)

theorem component_zero {x : ℂ} (h : x.im ≠ 0) {z : Space} (hz : component x z = 0) :
    z 0 + 2*x.re*z 1 = 0 ∧ z 2 + 2*x.re*z 3 = 0 := by
  have hh := congrArg Complex.im hz
  simp only [component,Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
    Complex.zero_im,mul_zero,zero_add] at hh
  have hs := (mul_eq_zero.mp hh).resolve_left h
  exact ⟨by simpa only [component,hs,Complex.ofReal_zero,mul_zero,add_zero,Complex.ofReal_eq_zero] using hz,hs⟩

theorem component_add (x : ℂ) (z w : Space) :
    component x (z+w) = component x z + component x w := by
  simp [component]
  ring

theorem component_smul (x : ℂ) (r : ℝ) (z : Space) :
    component x (r • z) = r • component x z := by
  simp [component,Complex.real_smul]
  ring

variable {p : ℕ} [Fact p.Prime] {a b : ℤ} (c : CMRoots p a b)

def transform : Space →ₗ[ℝ] Plane where
  toFun z := (component c.x z,component c.u z)
  map_add' _ _ := Prod.ext (component_add ..) (component_add ..)
  map_smul' _ _ := Prod.ext (component_smul ..) (component_smul ..)

theorem injective : Function.Injective (transform c) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨hx,hy⟩ := component_zero c.upper.ne' (congrArg Prod.fst hz)
  obtain ⟨hu,hv⟩ := component_zero c.lower.ne (congrArg Prod.snd hz)
  have aux (r s : ℝ) (h₁ : r + 2*(c.x:ℂ).re*s = 0) (h₂ : r + 2*(c.u:ℂ).re*s = 0) :
      r = 0 ∧ s = 0 := by
    have hh : ((c.u:ℂ).re - (c.x:ℂ).re)*s = 0 := by linear_combination (h₂-h₁)/2
    have hs := (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr c.ordered.ne)
    exact ⟨by simpa [hs] using h₁,hs⟩
  obtain ⟨h₀,h₁⟩ := aux _ _ hx hu
  obtain ⟨h₂,h₃⟩ := aux _ _ hy hv
  funext i
  fin_cases i <;> assumption

theorem bijective : Function.Bijective (transform c) := by
  have h : finrank ℝ Space = finrank ℝ Plane := by
    simp [Space,Plane,Module.finrank_prod,Complex.finrank_real_complex]
  exact ⟨injective c,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mp (injective c)⟩

def periods := LinearEquiv.ofBijective (transform c) (bijective c)
def basis : Basis (Fin 4) ℝ Plane := (Pi.basisFun ℝ (Fin 4)).map (periods c)
def lattice := Submodule.span ℤ (Set.range (basis c))

instance : DiscreteTopology (lattice c) := by unfold lattice; infer_instance
instance : IsZLattice ℝ (lattice c) := by unfold lattice; infer_instance

def point (z : Integers) : Plane := periods c (fun i => (z i : ℝ))

theorem mem (w : Plane) : w ∈ lattice c ↔ ∃ z, point c z = w := by
  rw [lattice,Basis.mem_span_iff_repr_mem]
  have h (i : Fin 4) : (basis c).repr w i = (periods c).symm w i := by
    simp [basis]
  simp only [h]
  constructor
  · intro hw
    choose z hz using hw
    exact ⟨z,(periods c).eq_symm_apply.mp (funext hz)⟩
  · rintro ⟨z,rfl⟩ i
    exact ⟨z i,by simp [point]⟩

#print axioms mem
end CDHDLog.HyperII.Period
