import Quartet

/-! A simultaneous sign change of the discriminants exchanges the two
quadratic factors and reverses the relative orientation within them. It
gives a four-cycle on the roots, or its inverse. -/
noncomputable section
namespace CDHDLog.HyperII
variable {K : Type} [Field K] {p : ℕ} {a b : ℤ} {x y u v : K}

structure Orbit (σ : K ≃+* K) (x y u v : K) : Prop where
  xu : σ x = u
  uy : σ u = y
  yv : σ y = v
  vx : σ v = x

theorem same_pair (hs : x+y = u+v) (hp : x*y = u*v) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  have hh : (x-u)*(x-v) = 0 := by linear_combination x*hs-hp
  rcases mul_eq_zero.mp hh with h|h
  · have := sub_eq_zero.mp h
    exact .inl ⟨this,by rw [this] at hs; exact add_left_cancel hs⟩
  · have := sub_eq_zero.mp h
    exact .inr ⟨this,by rw [this,add_comm v] at hs; exact add_right_cancel hs⟩

variable [CharZero K] [IsGalois ℚ K]

theorem Quartet.cycle (h : Quartet p a b x y u v) (hr : regular p a b) :
    ∃ σ : Gal(K/ℚ), Orbit σ.toRingEquiv x y u v := by
  obtain ⟨_,_,_,_,_,hd,he⟩ := hr
  obtain ⟨σ,hσ,hδ⟩ := both_signs hd he h.disc h.cross
  have hs : σ ((x+y)+(u+v)) = (x+y)+(u+v) := by rw [h.sum,map_intCast]
  simp only [map_add,map_sub] at hs hσ
  have h₁ : σ x + σ y = u+v := by linear_combination (hs+hσ)/2
  have h₂ : σ u + σ v = x+y := by linear_combination (hs-hσ)/2
  have h₃ : σ x * σ y = u*v := by rw [← map_mul,h.xy,h.uv,map_natCast]
  have h₄ : σ u * σ v = x*y := by rw [← map_mul,h.xy,h.uv,map_natCast]
  have hn : (x-y)*(u-v) ≠ 0 := by
    intro hz
    have hh := h.cross
    rw [hz,zero_pow (by decide : 2 ≠ 0)] at hh
    exact he (by rw [show (b+4*(p:ℤ))^2-4*(p:ℤ)*a^2 = 0 by exact_mod_cast hh.symm]; exact ⟨0,by simp⟩)
  rw [map_mul,map_sub,map_sub] at hδ
  rcases same_pair h₁ h₃ with ⟨hx,hy⟩|⟨hx,hy⟩ <;>
    rcases same_pair h₂ h₄ with ⟨hu,hv⟩|⟨hu,hv⟩
  · rw [hx,hy,hu,hv] at hδ
    exact (hn (by linear_combination hδ/2)).elim
  · exact ⟨σ,hx,hu,hy,hv⟩
  · exact ⟨σ.symm,σ.symm_apply_eq.mpr hu.symm,σ.symm_apply_eq.mpr hy.symm,
      σ.symm_apply_eq.mpr hv.symm,σ.symm_apply_eq.mpr hx.symm⟩
  · rw [hx,hy,hu,hv] at hδ
    exact (hn (by linear_combination hδ/2)).elim

#print axioms Quartet.cycle
end CDHDLog.HyperII
