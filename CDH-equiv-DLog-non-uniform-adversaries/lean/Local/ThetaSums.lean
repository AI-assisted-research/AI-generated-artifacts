import ThetaQuotient

/-! Two decompositions of a nonzero sum agree up to signs and permutation. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

variable {u v' w t : D.A}

theorem image_diagonal (hu : D.Image u) (hw : D.Image w) (ht : D.Image (u+u-w))
    (hne : u+u ≠ 0) : u = w ∨ u = -w := by
  obtain ⟨x,hx,rfl⟩ := hu
  obtain ⟨z,hz,rfl⟩ := hw
  rw [← map_add] at ht hne
  exact (D.πq_same _ _).mp (D.tangent hx (mt (D.πq_zero _).mpr hne) hz (D.image_hit ht))

theorem image_secant (hu : D.Image u) (hv : D.Image v') (hw : D.Image w)
    (ht : D.Image (u+v'-w)) (hne : u+v' ≠ 0) :
    (u = w ∨ u = -w) ∨ (v' = w ∨ v' = -w) := by
  by_cases he : u = v'
  · subst v'; exact .inl (D.image_diagonal hu hw ht hne)
  obtain ⟨x,hx,rfl⟩ := hu
  obtain ⟨y,hy,rfl⟩ := hv
  obtain ⟨z,hz,rfl⟩ := hw
  have hn : ¬ D.Same x y := by
    rw [D.πq_same]
    exact not_or.mpr ⟨he,mt eq_neg_iff_add_eq_zero.mp hne⟩
  rw [← map_add] at ht hne
  rw [← D.πq_same,← D.πq_same]
  exact D.secant (mt (D.πq_zero _).mpr hne) hx hy hz (D.sum_hit hy x)
    (by rw [add_comm]; exact D.sum_hit hx y) (D.image_hit ht) hn

theorem image_unique (hu : D.Image u) (hv : D.Image v') (hw : D.Image w) (ht : D.Image t)
    (h : u+v' ≠ -(u+v')) (e : u+v' = w+t) :
    (u=w ∧ v'=t) ∨ (u=t ∧ v'=w) := by
  have hn : u+v' ≠ 0 := by intro hf; simp [hf] at h
  by_cases h₁ : u = w
  · subst w; exact .inl ⟨rfl,add_left_cancel e⟩
  by_cases h₂ : u = t
  · subst t; rw [add_comm w] at e; exact .inr ⟨rfl,add_left_cancel e⟩
  exfalso
  have h₃ : v' ≠ w := fun hh => h₂ (add_right_cancel
    ((e.trans (add_comm w _)).trans (by rw [hh]) : u+v'=t+v'))
  have h₄ : v' ≠ t := fun hh => h₁ (add_right_cancel
    (e.trans (by rw [hh]) : u+v'=w+v'))
  have he : w ≠ t := by
    intro he
    subst t
    have hh := D.image_diagonal hw hu (by rw [← e,add_sub_cancel_left]; exact hv) (e ▸ hn)
    have hwu := hh.resolve_left (Ne.symm h₁)
    have hwv := (D.image_diagonal hw hv (by rw [← e,add_sub_cancel_right]; exact hu)
      (e ▸ hn)).resolve_left h₃.symm
    exact h (e.trans (by rw [neg_add,← hwu,← hwv]))
  have h₅ := D.image_secant hu hv hw (by rw [e,add_sub_cancel_left]; exact ht) hn
  have h₆ := D.image_secant hu hv ht (by rw [e,add_sub_cancel_right]; exact hw) hn
  rcases h₅ with (hw'|hw')|(hw'|hw') <;> try contradiction
  all_goals
    rcases h₆ with (ht'|ht')|(ht'|ht') <;> try contradiction
  · exact he (neg_injective (hw'.symm.trans ht'))
  · exact h (e.trans (by rw [hw',ht',neg_add,neg_neg,neg_neg]))
  · exact h (e.trans (by rw [hw',ht',neg_add,neg_neg,neg_neg,add_comm]))
  · exact he (neg_injective (hw'.symm.trans ht'))

#print axioms image_unique

end Normalized
end CDHDLog.HyperII.Series
