import TorusMaps
import ThetaPairs

/-! A linear endomorphism D of the universal cover invertible over ℂ
computes its kernel on the quotient by the cokernel on Λ. Apply this
without a prime-to-p condition to both 1−π and 1+π. -/
noncomputable section
namespace CDHDLog.HyperII.Period
open Matrix CDHDLog.HyperII.Lattice Theta

variable {p : ℕ} [Fact p.Prime] {a b : ℤ} (c : CMRoots p a b)

theorem kernel_card (g : Torus c →+ Torus c) (D : Plane ≃ₗ[ℂ] Plane)
    (m : M) (hD : ∀ z, D (point c z) = point c (m *ᵥ z))
    (hg : ∀ z, project c (D z) = project c z - g (project c z)) :
    Nat.card (Fix g) = Nat.card (Coker m) := by
  let h := AddMonoidHom.id (Torus c) - g
  let f : Integers →+ h.ker := {
    toFun z := ⟨project c (D.symm (point c z)),by
      change project c _ - g (project c _) = 0
      rw [← hg,D.apply_symm_apply,project_eq_zero,mem]
      exact ⟨_,rfl⟩⟩
    map_zero' := by
      apply Subtype.ext
      change project c (D.symm (point c 0)) = 0
      rw [show point c 0 = 0 by simp [point]; rfl,map_zero,map_zero]
    map_add' x y := by
      apply Subtype.ext
      change project c (D.symm (point c (x+y))) = project c _ + project c _
      rw [point_add,map_add,map_add] }
  have hs : Function.Surjective f := by
    rintro ⟨x,hx⟩
    obtain ⟨w,rfl⟩ := onto c x
    change project c w - g (project c w) = 0 at hx
    rw [← hg,project_eq_zero,mem] at hx
    obtain ⟨z,hz⟩ := hx
    refine ⟨z,Subtype.ext ?_⟩
    change project c (D.symm (point c z)) = project c w
    rw [hz,D.symm_apply_apply]
  have hk : LinearMap.ker f.toIntLinearMap = LinearMap.range (Matrix.toLin' m) := by
    ext z
    rw [LinearMap.mem_ker,LinearMap.mem_range]
    change f z = 0 ↔ ∃ w, m *ᵥ w = z
    rw [Subtype.ext_iff]
    change project c (D.symm (point c z)) = 0 ↔ _
    rw [project_eq_zero,mem]
    exact exists_congr fun w => by rw [← D.injective.eq_iff,hD,D.apply_symm_apply,
      (point_injective c).eq_iff]
  let e : Fix g ≃ h.ker := Equiv.subtypeEquivRight fun z => by
    change g z = z ↔ z - g z = 0
    rw [sub_eq_zero,eq_comm]
  exact Nat.card_congr ((e.trans (f.toIntLinearMap.quotKerEquivOfSurjective hs).symm.toEquiv).trans
    (Submodule.quotEquivOfEq _ _ hk).toEquiv)

theorem signed_injective (hp : 8100 < p) (g : Plane →ₗ[ℂ] Plane)
    (h : ∀ z, hermitian c (g z) (g z) = p * hermitian c z z) :
    Function.Bijective (LinearMap.id - g : Plane →ₗ[ℂ] Plane) := by
  suffices hi : Function.Injective (LinearMap.id - g : Plane →ₗ[ℂ] Plane) from
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  change z-g z = 0 at hz
  have hh := congrArg Complex.re (h z)
  rw [← sub_eq_zero.mp hz,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] at hh
  by_contra hn
  have h₁ : 1 < (p:ℝ) := by exact_mod_cast (show 1 < p by omega)
  nlinarith [hermitian_pos c z hn]

theorem signed (hp : 8100 < p) :
    Nat.card (Fix (π c)) = Nat.card (Coker (1-F p a b)) ∧
    Nat.card (Fix (-π c)) = Nat.card (Coker (1+F p a b)) := by
  constructor
  · apply kernel_card c _ (LinearEquiv.ofBijective _
      (signed_injective c hp (frob c) (fun z => similitude c z z)))
    · intro z
      change point c z - frob c (point c z) = _
      rw [(on_periods c z).1,sub_mulVec,one_mulVec,point_sub]
    · intro z
      change project c (z - frob c z) = _
      rw [map_sub,project_frob]
  · have hh (z : Plane) : hermitian c ((-frob c) z) ((-frob c) z) = p * hermitian c z z := by
      rw [← similitude]
      simp [hermitian]
    apply kernel_card c _ (LinearEquiv.ofBijective _ (signed_injective c hp _ hh))
    · intro z
      change point c z - -frob c (point c z) = _
      rw [(on_periods c z).1,add_mulVec,one_mulVec,point_add,sub_neg_eq_add]
    · intro z
      change project c (z - -frob c z) = _
      rw [map_sub,map_neg,AddMonoidHom.neg_apply,project_frob]

#print axioms signed
end CDHDLog.HyperII.Period
