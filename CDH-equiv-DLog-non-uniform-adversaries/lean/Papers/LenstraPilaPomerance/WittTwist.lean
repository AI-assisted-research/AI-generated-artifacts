import WittEmbedding

/-! Extend an automorphism of the algebraic numbers to ℂ by
fixing a transcendence basis. This lets one orient both pairs of roots
without changing the original p-adic valuation. -/
noncomputable section
namespace CDHDLog.HyperII.Witt
open MvPolynomial

theorem extended (σ : Gal(Qbar/ℚ)) :
    ∃ τ : ℂ ≃+* ℂ, ∀ x : Qbar, τ x = (σ x : ℂ) := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis Qbar ℂ
  let f : s → ℂ := Subtype.val
  let S := Algebra.adjoin Qbar (Set.range f)
  let e : MvPolynomial s Qbar ≃ₐ[Qbar] S := hs.1.aevalEquiv
  let h : S ≃+* S :=
    (e.symm.toRingEquiv.trans (MvPolynomial.mapEquiv s σ.toRingEquiv)).trans e.toRingEquiv
  have hh (x : Qbar) : h (algebraMap Qbar S x) = algebraMap Qbar S (σ x) := by
    change e ((MvPolynomial.mapEquiv s σ.toRingEquiv) (e.symm (algebraMap Qbar S x))) = _
    rw [e.symm.commutes]
    change e ((MvPolynomial.mapEquiv s σ.toRingEquiv) (C x)) = _
    rw [MvPolynomial.mapEquiv_apply,MvPolynomial.map_C]
    exact e.commutes _
  let : IsAlgClosure S ℂ := IsAlgClosed.isAlgClosure_of_transcendence_basis f hs
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ h,fun x => ?_⟩
  change IsAlgClosure.equivOfEquiv ℂ ℂ h (algebraMap S ℂ (algebraMap Qbar S x)) = _
  rw [IsAlgClosure.equivOfEquiv_algebraMap,hh]
  rfl

#print axioms extended
end CDHDLog.HyperII.Witt
