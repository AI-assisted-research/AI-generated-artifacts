import ThetaCoordinates

/-! Every multiplier of the half-periods is a pairing with a node. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

include D in
theorem sign_character (d : T2 → Res v) (hn : d 0 ≠ 0)
    (h : ∀ s t, d (s+t) = d s * d t) : ∃ s, ∀ t, d t = eta v s t := by
  have he : ∃ s, ∑ t, eta v s t * d t ≠ 0 := by
    by_contra! h0
    have hh : ∑ s, ∑ t, eta v s t * d t = 0 := by simp [h0]
    rw [Finset.sum_comm] at hh
    simp_rw [← Finset.sum_mul,eta_swap v _ _,eta_sum] at hh
    simp [ite_mul,hn] at hh
    exact (pow_ne_zero 4 D.two_ne) (by norm_num; exact hh)
  obtain ⟨s,hs⟩ := he
  refine ⟨s,fun t => ?_⟩
  have hh := Equiv.sum_comp (Equiv.addRight t) fun u => eta v s u * d u
  change ∑ u, eta v s (u+t) * d (u+t) = _ at hh
  have h₁ : eta v s t * d t = 1 := by
    apply mul_right_cancel₀ hs
    rw [one_mul,Finset.mul_sum]
    refine Eq.trans ?_ hh
    exact Finset.sum_congr rfl fun u _ => by rw [eta_add',h]; ring
  apply mul_left_cancel₀ (eta_ne v s t)
  rw [h₁,← sq,eta_sq]

theorem delta_node {z : Plane} (hz : z ∈ D.null) :
    ∃ s, ∀ t, D.delta hz (node c t) = eta v s t := by
  refine D.sign_character (fun t => D.delta hz (node c t)) (D.delta_ne hz _) fun u t => ?_
  rw [← D.delta_rel hz (node_sum c _ _),D.delta_add]

theorem two_signs {x : Plane} (hx : x+x ∈ D.null) :
    ∃ s, ∀ t u, D.coord t x ≠ 0 → D.coord u x ≠ 0 →
      paritySign v (s+t) = paritySign v (s+u) := by
  obtain ⟨k,hk,h⟩ := D.g_factor hx (-x)
  obtain ⟨s,hs⟩ := D.delta_node hx
  have he (t : T2) (ht : D.coord t x ≠ 0) : k * paritySign v (s+t) = -paritySign v s := by
    have hh := h (node c t)
    rw [neg_add_cancel_left,hs] at hh
    change D.coord t x = k*eta v s t*D.coord t (-x) at hh
    rw [D.coord_neg] at hh
    rw [paritySign_add v c D.seed.ord.ha]
    apply mul_right_cancel₀ ht
    linear_combination paritySign v s * hh
  exact ⟨s,fun t u ht hu => mul_left_cancel₀ hk ((he t ht).trans (he u hu).symm)⟩

#print axioms two_signs

end Normalized
end CDHDLog.HyperII.Series
