import ThetaMonomials

/-! A quadratic form vanishing on the sixteen Kummer nodes is identically zero. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

def ev (v : Valuation ℂ Γ) (y : Plane) : Dual v := LinearMap.proj y

def sample : D.quadrics →ₗ[Res v] (T2 → Res v) where
  toFun f t := f.val (ev v (node c t))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem wave_mem (r : EvenSet) : wave v r.val ∈ D.sample.range := by
  obtain ⟨j,hj,h⟩ := D.square_transform
  have hn := mul_ne_zero hj ((D.fourth_ne _).mpr r.property)
  apply (Submodule.smul_mem_iff _ hn).mp
  refine ⟨⟨∑ u, wave v r.val u • D.monomial (node c u) (node c u),
    D.quadrics.sum_mem fun u _ => D.quadrics.smul_mem _ (D.mono_mem _ _)⟩,?_⟩
  ext t
  change (∑ u, wave v r.val u • D.monomial (node c u) (node c u)) (ev v (node c t)) =
      (j * D.fourth r.val) * wave v r.val t
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,monomial,ev,LinearMap.proj_apply,sq]
    using h r.val t

include D in
theorem wave_indep : LinearIndependent (Res v) (fun r : EvenSet => wave v r.val) := by
  rw [Fintype.linearIndependent_iff]
  intro d hd r
  have h (t : T2) : ∑ i : EvenSet, d i * eta v i.val t = 0 := by
    apply mul_right_cancel₀ (paritySign_ne v t)
    rw [zero_mul,Finset.sum_mul]
    simpa [wave,mul_assoc] using congrFun hd t
  have he : ∑ t, (∑ i : EvenSet, d i * eta v i.val t) * eta v r.val t = 0 := by simp [h]
  simp only [Finset.sum_mul,mul_assoc] at he
  rw [Finset.sum_comm] at he
  simp only [← Finset.mul_sum,eta_orthogonal,Subtype.val_inj,mul_ite,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true] at he
  exact (mul_eq_zero.mp he).resolve_right (by
    rw [show (16:Res v) = 2^4 by norm_num]; exact pow_ne_zero _ D.two_ne)

theorem sample_inj : Function.Injective D.sample := by
  let W : EvenSet → D.sample.range := fun i => ⟨_,D.wave_mem i⟩
  have h : LinearIndependent (Res v) W :=
    LinearIndependent.of_comp D.sample.range.subtype D.wave_indep
  have hl := h.fintype_card_le_finrank
  rw [even_card] at hl
  have hu := D.quad_dim
  have he := D.sample.finrank_range_add_finrank_ker
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.finrank_eq_zero.mp
  omega

theorem quad_eq {f h : Dual v → Res v} (hf : f ∈ D.quadrics) (hh : h ∈ D.quadrics)
    (he : ∀ t, f (ev v (node c t)) = h (ev v (node c t))) : f = h :=
  congrArg Subtype.val (D.sample_inj (a₁:=⟨f,hf⟩) (a₂:=⟨h,hh⟩) (funext he))

#print axioms quad_eq

end Normalized
end CDHDLog.HyperII.Series
