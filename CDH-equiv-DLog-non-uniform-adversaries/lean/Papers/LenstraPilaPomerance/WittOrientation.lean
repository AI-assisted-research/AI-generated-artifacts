import WittValuation

/-! HyperII pp. 35–37. Choose a complex embedding ε of W whose
extended valuation is small on the two prescribed roots and unit on
their complex conjugates. The sign of the additive valuation is
expressed as a strict comparison with 1 for the multiplicative one. -/
noncomputable section
namespace CDHDLog.HyperII.Witt
variable {p : ℕ} [Fact p.Prime] {a b : ℤ}

structure Choice (c : CMRoots p a b) where
  A : Extension p
  e : ℂ ≃+* E p
  x : A.v (e c.x) < 1
  y : A.v (e c.y) = 1
  u : A.v (e c.u) < 1
  v : A.v (e c.v) = 1

namespace Choice
variable {c : CMRoots p a b} (d : Choice c)

def ε := d.e.symm.toRingHom.comp (inclusion p)
def value := d.A.v.comap d.e.toRingHom

theorem injective : Function.Injective d.ε :=
  d.e.symm.injective.comp (inclusion_inj p)

theorem compatible (x : W p) : d.value (d.ε x) = d.A.v (inclusion p x) := by
  change d.A.v (d.e (d.e.symm _)) = _
  rw [RingEquiv.apply_symm_apply]

theorem units (x : W p) : d.value (d.ε x) = 1 ↔ IsUnit x := by
  rw [d.compatible,d.A.unit]

theorem uniformizer : d.value p < 1 := by
  change d.A.v (d.e p) < 1
  rw [map_natCast]
  exact d.A.small

theorem orientation (z : ℂ)
    (h : z = c.x ∨ z = c.y ∨ z = c.u ∨ z = c.v) :
    d.value z < 1 ↔ z = c.x ∨ z = c.u := by
  have hx : d.value c.x < 1 := d.x
  have hu : d.value c.u < 1 := d.u
  have hy : d.value c.y = 1 := d.y
  have hv : d.value c.v = 1 := d.v
  constructor
  · intro hs
    rcases h with rfl|rfl|rfl|rfl
    · exact .inl rfl
    · exact (hs.ne hy).elim
    · exact .inr rfl
    · exact (hs.ne hv).elim
  · rintro (rfl|rfl) <;> assumption

end Choice

theorem oriented (c : CMRoots p a b) (hr : regular p a b) : Nonempty (Choice c) := by
  obtain ⟨A⟩ := extension p
  obtain ⟨ε⟩ := identification p
  let e := ε.symm
  let f := e.toRingHom.comp (algebraMap Qbar ℂ)
  have he : Quartet p a b (f c.x) (f c.y) (f c.u) (f c.v) := by
    constructor
    · rw [← map_mul,c.roots.xy,map_natCast]
    · rw [← map_mul,c.roots.uv,map_natCast]
    · rw [← map_add,← map_add,← map_add,c.roots.sum,map_intCast]
    · rw [← map_add,← map_add,← map_mul,c.roots.prod,map_intCast]
  obtain ⟨σ,hσ⟩ := c.roots.cycle hr
  obtain ⟨τ,hτ⟩ := extended σ
  have hx : τ c.x = c.u := (hτ _).trans (congrArg Subtype.val hσ.xu)
  have hu : τ c.u = c.y := (hτ _).trans (congrArg Subtype.val hσ.uy)
  have hy : τ c.y = c.v := (hτ _).trans (congrArg Subtype.val hσ.yv)
  have hv : τ c.v = c.x := (hτ _).trans (congrArg Subtype.val hσ.vx)
  obtain ⟨h₁,h₂⟩ := A.pairs he hr.2.1
  rcases h₁ with ⟨h₁,h₂'⟩|⟨h₁,h₂'⟩ <;> rcases h₂ with ⟨h₃,h₄⟩|⟨h₃,h₄⟩
  · exact ⟨⟨A,e,h₁,h₂',h₃,h₄⟩⟩
  · refine ⟨⟨A,τ.symm.trans e,?_,?_,?_,?_⟩⟩ <;>
      simp only [RingEquiv.trans_apply,τ.symm_apply_eq.mpr hv.symm,τ.symm_apply_eq.mpr hu.symm,
        τ.symm_apply_eq.mpr hx.symm,τ.symm_apply_eq.mpr hy.symm] <;> first | exact h₄ | exact h₃ | exact h₁ | exact h₂'
  · refine ⟨⟨A,τ.trans e,?_,?_,?_,?_⟩⟩ <;>
      simp only [RingEquiv.trans_apply,hx,hy,hu,hv] <;> first | exact h₄ | exact h₃ | exact h₁ | exact h₂'
  · refine ⟨⟨A,(τ.trans τ).trans e,?_,?_,?_,?_⟩⟩ <;>
      simp only [RingEquiv.trans_apply,hx,hy,hu,hv] <;> first | exact h₄ | exact h₃ | exact h₁ | exact h₂'

#print axioms oriented
end CDHDLog.HyperII.Witt
