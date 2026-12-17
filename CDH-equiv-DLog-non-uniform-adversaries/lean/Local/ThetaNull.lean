import ThetaProportional

/-! The subgroup of periods of the reduced Kummer map. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

theorem mono_constant {x y z : Plane} {k : Res v} (hk : k ≠ 0)
    (h : ∀ t, D.K x (node c t) * D.K y (node c t) = k * D.K z (node c t)^2) :
    D.Same x z := by
  have he := D.quad_eq (D.mono_mem x y) (D.quadrics.smul_mem k (D.mono_mem z z))
    (fun t => by have h₀ := h t; rw [sq] at h₀; exact h₀)
  obtain ⟨u,hu⟩ := D.k_some z
  have hx : D.K x (node c u) ≠ 0 := left_ne_zero_of_mul
    ((h u).symm ▸ mul_ne_zero hk (pow_ne_zero _ hu) : D.K x (node c u)*D.K y (node c u) ≠ 0)
  refine ⟨_,div_ne_zero hx hu,fun t => ?_⟩
  let L : Dual v := D.K x (node c u) • ev v t - D.K x t • ev v (node c u)
  have hl : L (D.K x) = 0 := sub_eq_zero.mpr (mul_comm _ _)
  have hh : L (D.K x) * L (D.K y) = k * (L (D.K z) * L (D.K z)) := congrFun he L
  rw [hl,zero_mul,← sq] at hh
  have hz : L (D.K z) = 0 := by simpa [hk] using hh.symm
  rw [div_mul_eq_mul_div,eq_div_iff hu]
  exact (sub_eq_zero.mp hz).symm

theorem shift_same {z : Plane} (hz : D.Same z 0) (x : Plane) : D.Same (x+z) x := by
  obtain ⟨k,hk,h⟩ := hz
  have he (t : Plane) : D.K t z = k * D.K t 0 := by
    rw [D.k_swap,h,D.k_swap 0]; ring
  apply D.mono_constant (y:=x-z) (pow_ne_zero 2 hk)
  intro t
  rw [D.k_mul,he,he,D.k_zero,D.k_zero,K]; ring

def null : AddSubgroup Plane where
  carrier := {z | D.Same z 0}
  zero_mem' := D.same_refl _
  add_mem' := fun {x _y} hx hy => (D.shift_same hy x).trans hx
  neg_mem' := fun {x} hx => (D.same_neg x).trans hx

theorem mem_null {z : Plane} : z ∈ D.null ↔ D.Same z 0 := Iff.rfl
theorem lat_mem (l : Lat) : lat c l ∈ D.null := D.same_lat ⟨l,(zero_add _).symm⟩
theorem null_shift {z : Plane} (hz : z ∈ D.null) (x : Plane) : D.Same (x+z) x :=
  D.shift_same hz x

theorem same_sub {x y : Plane} (h : x-y ∈ D.null) : D.Same x y := by
  simpa only [add_sub_cancel] using D.null_shift h y

theorem null_f {z : Plane} (hz : z ∈ D.null) : frob c z ∈ D.null := by
  obtain ⟨j,hj,h⟩ := D.k_f
  obtain ⟨k,hk,he⟩ := D.mem_null.mp hz
  refine ⟨_,pow_ne_zero p hk,fun t => ?_⟩
  obtain ⟨w,rfl⟩ := frob_onto c t
  rw [h,he,← map_zero (frob c),h,map_zero,mul_pow]
  ring

#print axioms shift_same

end Normalized
end CDHDLog.HyperII.Series
