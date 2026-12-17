import Polarization

/-! HyperII pp. 35–37. Embed the actual p-typical Witt ring of the algebraic
closure of the residue field in ℂ. No continuity for its archimedean
topology is claimed. -/
noncomputable section
namespace CDHDLog.HyperII.Witt
open Cardinal

abbrev Residue (p : ℕ) [Fact p.Prime] := AlgebraicClosure (ZMod p)
abbrev W (p : ℕ) [Fact p.Prime] := WittVector p (Residue p)
abbrev K (p : ℕ) [Fact p.Prime] := FractionRing (W p)
abbrev E (p : ℕ) [Fact p.Prime] := AlgebraicClosure (K p)

variable (p : ℕ) [Fact p.Prime]

theorem characteristic : CharZero (W p) := by
  apply (CharZero.charZero_iff_forall_prime_ne_zero _).mpr
  intro q hq h
  have he := congrArg (WittVector.constantCoeff : W p →+* Residue p) h
  rw [map_natCast,map_zero,CharP.cast_eq_zero_iff _ p] at he
  have hp := (Fact.out : p.Prime)
  obtain rfl := (Nat.dvd_prime hq).mp he |>.resolve_left hp.ne_one
  exact WittVector.p_nonzero _ _ h

theorem size : #(W p) = 𝔠 := by
  let e : W p ≃ (ℕ → Residue p) := ⟨WittVector.coeff,WittVector.mk p,fun _ => rfl,fun _ => rfl⟩
  rw [Cardinal.mk_congr e,mk_arrow,lift_id,lift_id,mk_nat]
  apply power_aleph0_of_le_continuum (two_le_iff.mpr ⟨0,1,zero_ne_one⟩)
  apply (Algebra.IsAlgebraic.cardinalMk_le_max (ZMod p) (Residue p)).trans
  exact (max_le (lt_aleph0_of_finite _).le le_rfl).trans aleph0_lt_continuum.le

theorem closure_size : #(E p) = 𝔠 := by
  have hk : #(K p) = 𝔠 := (mk_fractionRing _).trans (size p)
  apply le_antisymm
  · apply (Algebra.IsAlgebraic.cardinalMk_le_max (K p) (E p)).trans
    exact max_le hk.le aleph0_lt_continuum.le
  · exact hk.ge.trans (mk_le_of_injective (algebraMap (K p) (E p)).injective)

theorem identification : Nonempty (E p ≃+* ℂ) := by
  let : CharZero (W p) := characteristic p
  apply IsAlgClosed.ringEquiv_of_equiv_of_charZero
  · rw [closure_size]; exact aleph0_lt_continuum
  · exact Cardinal.eq.mp ((closure_size p).trans mk_complex.symm)

theorem embedding : ∃ ε : W p →+* ℂ, Function.Injective ε := by
  obtain ⟨e⟩ := identification p
  exact ⟨e.toRingHom.comp ((algebraMap (K p) (E p)).comp (algebraMap (W p) (K p))),
    e.injective.comp ((algebraMap (K p) (E p)).injective.comp (IsFractionRing.injective _ _))⟩

#print axioms embedding
end CDHDLog.HyperII.Witt
