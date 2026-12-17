import PadicPairs

/-! One p-adic embedding for the chosen CM-type. The construction also
separates all positive powers of the four roots. -/
noncomputable section
namespace CDHDLog.HyperII
variable {K : Type} [Field K] [CharZero K] [IsGalois ℚ K]
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {x y u v : K}

def Place (p : ℕ) [Fact p.Prime] (x y u v : K) : Prop :=
  ∃ e : K →ₐ[ℚ] PadicAlgCl p,
    ‖e x‖ < 1 ∧ ‖e y‖ = 1 ∧ ‖e u‖ < 1 ∧ ‖e v‖ = 1

theorem Quartet.place (h : Quartet p a b x y u v) (hr : regular p a b) :
    Place p x y u v := by
  let e : K →ₐ[ℚ] PadicAlgCl p := IsAlgClosed.lift
  have he : Quartet p a b (e x) (e y) (e u) (e v) := by
    constructor
    · rw [← map_mul,h.xy,map_natCast]
    · rw [← map_mul,h.uv,map_natCast]
    · rw [← map_add,← map_add,← map_add,h.sum,map_intCast]
    · rw [← map_add,← map_add,← map_mul,h.prod,map_intCast]
  obtain ⟨σ,hσ⟩ := h.cycle hr
  have hx : σ x = u := hσ.xu
  have hu : σ u = y := hσ.uy
  have hy : σ y = v := hσ.yv
  have hv : σ v = x := hσ.vx
  obtain ⟨h₁,h₂⟩ := unit_pairs he hr.2.1
  rcases h₁ with ⟨h₁,h₂'⟩|⟨h₁,h₂'⟩ <;> rcases h₂ with ⟨h₃,h₄⟩|⟨h₃,h₄⟩
  · exact ⟨e,h₁,h₂',h₃,h₄⟩
  · refine ⟨e.comp σ.symm.toAlgHom,?_⟩
    simp only [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,
      σ.symm_apply_eq.mpr hv.symm,σ.symm_apply_eq.mpr hu.symm,
      σ.symm_apply_eq.mpr hx.symm,σ.symm_apply_eq.mpr hy.symm]
    exact ⟨h₄,h₃,h₁,h₂'⟩
  · refine ⟨e.comp σ.toAlgHom,?_⟩
    simp only [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,hx,hy,hu,hv]
    exact ⟨h₃,h₄,h₂',h₁⟩
  · refine ⟨e.comp (σ.trans σ).toAlgHom,?_⟩
    simp only [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,AlgEquiv.trans_apply,hx,hy,hu,hv]
    exact ⟨h₂',h₁,h₄,h₃⟩

theorem Quartet.powers (h : Quartet p a b x y u v) (hr : regular p a b)
    {n : ℕ} (hn : 0 < n) :
    x^n ≠ y^n ∧ x^n ≠ u^n ∧ x^n ≠ v^n ∧ y^n ≠ u^n ∧ y^n ≠ v^n ∧ u^n ≠ v^n := by
  obtain ⟨e,hx,hy,hu,hv⟩ := h.place hr
  have sep (r s : K) (hr : ‖e r‖ < 1) (hs : ‖e s‖ = 1) : r^n ≠ s^n := by
    intro he
    have hh := congrArg (fun z => ‖e z‖) he
    simp only [map_pow,norm_pow,hs,one_pow] at hh
    exact (pow_lt_one₀ (norm_nonneg _) hr hn.ne').ne hh
  have hxy := sep x y hx hy
  have hxv := sep x v hx hv
  have huy := sep u y hu hy
  have huv := sep u v hu hv
  obtain ⟨σ,hσ⟩ := h.cycle hr
  have hs : x^n ≠ u^n := by
    intro he
    exact huy (by simpa only [map_pow,hσ.xu,hσ.uy] using congrArg σ.toRingEquiv he)
  have ht : y^n ≠ v^n := by
    intro he
    exact hxv (by simpa only [map_pow,hσ.vx,hσ.yv] using congrArg σ.toRingEquiv he.symm)
  exact ⟨hxy,hs,hxv,huy.symm,ht,huv⟩

#print axioms Quartet.place
#print axioms Quartet.powers
end CDHDLog.HyperII
