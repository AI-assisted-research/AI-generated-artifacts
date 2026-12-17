import ThetaTwoTorsion

/-! The Kummer map identifies precisely the opposite points of the quotient. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

theorem non_null {z : Plane} (hz : z ∉ D.null) : ∃ t, D.Cut t ∧ D.K z t ≠ 0 := by
  by_contra! h
  have hx := (D.cut_node _).mpr (slot_color 0)
  have hy := (D.cut_node _).mpr (slot_color 1)
  exact hz (D.null_of_cut hx hy ((D.k_nodes _ _).mpr (slot_pair (by decide)))
    ((D.cut_iff z).mpr (h 0 D.cut_zero)) (h _ hx) (h _ hy))

theorem same_product {x y : Plane} (h : D.Same x y) :
    ∃ k : Res v, ∀ L : Dual v, L (D.K (x+y)) * L (D.K (x-y)) =
      k * (L (D.K (x+x)) * L (D.K 0)) := by
  obtain ⟨k,_,he⟩ := h.symm
  have hh (t : Plane) : D.K t y = k * D.K t x := by rw [D.k_swap,he,D.k_swap x]; ring
  have e := D.quad_eq (D.mono_mem (x+y) (x-y)) (D.quadrics.smul_mem (k^2) (D.mono_mem (x+x) 0))
    (fun t => by
      change D.K (x+y) (node c t)*D.K (x-y) (node c t) =
        k^2*(D.K (x+x) (node c t)*D.K 0 (node c t))
      rw [D.k_mul,hh,hh,← sub_self x, D.k_mul x x]
      ring)
  exact ⟨k^2,congrFun e⟩

theorem same_iff (x y : Plane) : D.Same x y ↔ x-y ∈ D.null ∨ x+y ∈ D.null := by
  refine ⟨fun h => ?_,fun h => h.elim D.same_sub fun he =>
    (D.same_sub (y:=-y) (by rwa [sub_neg_eq_add])).trans (D.same_neg y)⟩
  obtain ⟨k,H⟩ := D.same_product h
  by_contra! hn
  obtain ⟨t,ht,ht'⟩ := D.non_null hn.1
  obtain ⟨w,hw,hw'⟩ := D.non_null hn.2
  have he (u : Plane) (hu : D.Cut u) : D.K (x+y) u * D.K (x-y) u = 0 := by
    have hh := H (ev v u)
    change D.K (x+y) u * D.K (x-y) u = k * (D.K (x+x) u * D.K 0 u) at hh
    rwa [D.cut_k hu,mul_zero,mul_zero] at hh
  have ht₀ := (mul_eq_zero.mp (he t ht)).resolve_right ht'
  have hw₀ := (mul_eq_zero.mp (he w hw)).resolve_left hw'
  have hf := H (ev v t + ev v w)
  change (D.K (x+y) t + D.K (x+y) w) * (D.K (x-y) t + D.K (x-y) w) =
    k * (_ * (D.K 0 t + D.K 0 w)) at hf
  rw [ht₀,hw₀,D.cut_k ht,D.cut_k hw,zero_add,add_zero,zero_add,mul_zero,mul_zero] at hf
  exact mul_ne_zero hw' ht' hf

#print axioms same_iff

end Normalized
end CDHDLog.HyperII.Series
