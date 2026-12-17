import Mathlib

/-! Reduction of complex theta values at a chosen place. The extension
of the residue map to a multiplicative angular component allows a
simultaneous normalization at different points. Provisional, lean_coder. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Polynomial IsLocalRing

theorem closed_residue (A : ValuationSubring ℂ) : IsAlgClosed (ResidueField A) := by
  apply IsAlgClosed.of_exists_root
  intro f hf hi
  have hl : f ∈ lifts (residue A) := f.lifts_iff_coeff_lifts.mpr (fun _ => residue_surjective _)
  obtain ⟨g,hg,hdeg,hm⟩ := lifts_and_natDegree_eq_and_monic hl hf
  let i := algebraMap A ℂ
  have hd : (g.map i).degree ≠ 0 :=
    (natDegree_pos_iff_degree_pos.mp (by rw [hm.natDegree_map,hdeg]; exact hi.natDegree_pos)).ne'
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root _ hd
  have hint : IsIntegral A z := ⟨g,hm,by rw [← eval_map]; exact hz⟩
  obtain ⟨x,rfl⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp hint
  have h : g.eval x = 0 := by
    apply (show Function.Injective i from Subtype.val_injective)
    rw [map_zero,← eval_map_apply]; exact hz
  exact ⟨residue A x,by rw [← hg,eval_map_apply,h,map_zero]⟩

private abbrev units_divisible (k : Type) [Field k] [IsAlgClosed k] :
    DivisibleBy (Additive kˣ) ℤ := by
  have h (x : kˣ) (n : ℕ) (hn : 0 < n) : ∃ y : kˣ, y^n = x := by
    obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (x:k) hn
    have hn' : y ≠ 0 := fun e => x.ne_zero (by rw [← hy,e,zero_pow hn.ne'])
    exact ⟨Units.mk0 y hn',Units.ext (by simpa using hy)⟩
  have hh (x : Additive kˣ) (n : ℤ) (hn : n ≠ 0) : ∃ y, n • y = x := by
    cases n with
    | ofNat n =>
      obtain ⟨y,hy⟩ := h x.toMul n (Nat.pos_of_ne_zero (fun e => hn (by rw [e]; rfl)))
      exact ⟨Additive.ofMul y,by apply Additive.toMul.injective; simpa using hy⟩
    | negSucc n =>
      obtain ⟨y,hy⟩ := h x.toMul (n+1) (by omega)
      exact ⟨-Additive.ofMul y,by
        rw [Int.negSucc_eq,neg_smul,smul_neg,neg_neg,← Nat.cast_succ,natCast_zsmul]
        exact congrArg Additive.ofMul hy⟩
  exact ⟨fun x n => if hn : n = 0 then 0 else (hh x n hn).choose,fun x => by simp,
    fun {n} x hn => by rw [dite_eq_right hn]; exact (hh x n hn).choose_spec⟩

private def withZero {k : Type} [Field k] (f : ℂˣ →* kˣ) : ℂ →*₀ k where
  toFun x := if h : x = 0 then 0 else (f (Units.mk0 x h) : k)
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    simp [hx,hy,Units.mk0_mul]

theorem angular_exists (A : ValuationSubring ℂ) :
    ∃ ac : ℂ →*₀ ResidueField A, ∀ x : A, IsUnit x → ac x = residue A x := by
  let k := ResidueField A
  let : IsAlgClosed k := closed_residue A
  let := units_divisible k
  let := (Module.Baer.of_divisible (Additive kˣ)).injective
  let i := Units.map (algebraMap A ℂ).toMonoidHom
  let r := Units.map (residue A).toMonoidHom
  have hi : Function.Injective i := Units.map_injective Subtype.val_injective
  obtain ⟨f,hf⟩ := Module.Injective.out (MonoidHom.toAdditive i).toIntLinearMap
    (show Function.Injective _ from hi) (MonoidHom.toAdditive r).toIntLinearMap
  let g : ℂˣ →* kˣ := MonoidHom.toAdditive.symm f.toAddMonoidHom
  refine ⟨withZero g,?_⟩
  rintro _ ⟨x,rfl⟩
  have hg : g (i x) = r x := congrArg Additive.toMul (hf (Additive.ofMul x))
  have hne : ((x.val:A):ℂ) ≠ 0 := (i x).ne_zero
  change (if h : ((x.val:A):ℂ) = 0 then 0 else (g (Units.mk0 _ h) : k)) = _
  rw [dite_eq_right hne,show Units.mk0 _ hne = i x from Units.ext rfl,hg]
  rfl

#print axioms angular_exists
end CDHDLog.HyperII.Series
