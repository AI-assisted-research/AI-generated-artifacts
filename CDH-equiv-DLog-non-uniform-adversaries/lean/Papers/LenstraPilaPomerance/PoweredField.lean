import CMPlace

/-! HyperII 7.8. The orbit of each positive power has at least four
elements. The original root has degree at most four, so every such
power generates the same field of degree four. -/
noncomputable section
namespace CDHDLog.HyperII
open Polynomial IntermediateField
variable {K : Type} [Field K] {p : ℕ} {a b : ℤ} {x y u v : K}

theorem quartic_degree (p : ℕ) (a b : ℤ) : (quartic p a b).natDegree = 4 := by
  unfold quartic
  compute_degree!

theorem quartic_monic (p : ℕ) (a b : ℤ) : (quartic p a b).Monic := by
  rw [Monic,leadingCoeff,quartic_degree]
  unfold quartic
  compute_degree!

theorem Quartet.root (h : Quartet p a b x y u v) : aeval x (quartic p a b) = 0 := by
  simp [quartic]
  rw [← h.sum,← h.prod,← h.xy]
  ring

theorem Quartet.integral (h : Quartet p a b x y u v) : IsIntegral ℤ x :=
  ⟨quartic p a b,quartic_monic _ _ _,h.root⟩

variable [CharZero K] [IsGalois ℚ K] [Fact p.Prime]

theorem Quartet.lower (h : Quartet p a b x y u v) (hr : regular p a b)
    {n : ℕ} (hn : 0 < n) : 4 ≤ (minpoly ℚ (x^n)).natDegree := by
  classical
  let f := minpoly ℚ (x^n)
  have hf : f ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral _)
  have hx : aeval (x^n) f = 0 := minpoly.aeval _ _
  obtain ⟨σ,hσ⟩ := h.cycle hr
  have move (t : K) (ht : aeval (t^n) f = 0) : aeval ((σ.toRingEquiv t)^n) f = 0 := by
    change aeval ((σ t)^n) f = 0
    rw [← map_pow,aeval_algHom_apply,ht,map_zero]
  have hu := move _ hx
  rw [hσ.xu] at hu
  have hy := move _ hu
  rw [hσ.uy] at hy
  have hv := move _ hy
  rw [hσ.yv] at hv
  let s : Finset K := {x^n,y^n,u^n,v^n}
  have hs : s ⊆ (f.aroots K).toFinset := by
    intro t ht
    rw [Multiset.mem_toFinset,mem_aroots]
    refine ⟨hf,?_⟩
    simp only [s,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl <;> assumption
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h.powers hr hn
  have hc : s.card = 4 := by
    simp [s,h₁,h₂,h₃,h₄,h₅,h₆]
  rw [← hc]
  exact (Finset.card_le_card hs).trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans natDegree_map_le))

theorem Quartet.minimal (h : Quartet p a b x y u v) (hr : regular p a b) :
    (quartic p a b).map (algebraMap ℤ ℚ) = minpoly ℚ x := by
  have hd := h.lower hr (show 0 < 1 by decide)
  rw [pow_one] at hd
  refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (Algebra.IsIntegral.isIntegral _))
    ((quartic_monic _ _ _).map _) (minpoly.dvd ℚ x ?_) ?_
  · rw [aeval_map_algebraMap,h.root]
  · exact natDegree_map_le.trans ((quartic_degree _ _ _).le.trans hd)

theorem Quartet.field (h : Quartet p a b x y u v) (hr : regular p a b)
    {n : ℕ} (hn : 0 < n) :
    ℚ⟮x^n⟯ = ℚ⟮x⟯ ∧ (minpoly ℚ (x^n)).natDegree = 4 := by
  have ht := adjoin.finrank (Algebra.IsIntegral.isIntegral (R:=ℚ) x)
  rw [← h.minimal hr,(quartic_monic p a b).natDegree_map,quartic_degree] at ht
  have hn' := adjoin.finrank (Algebra.IsIntegral.isIntegral (R:=ℚ) (x^n))
  have he : ℚ⟮x^n⟯ = ℚ⟮x⟯ := eq_of_le_of_finrank_le
    (adjoin_simple_le_iff.mpr (pow_mem (mem_adjoin_simple_self _ _) _))
    (by rw [ht,hn']; exact h.lower hr hn)
  rw [he,ht] at hn'
  exact ⟨he,hn'.symm⟩

#print axioms Quartet.field
end CDHDLog.HyperII
