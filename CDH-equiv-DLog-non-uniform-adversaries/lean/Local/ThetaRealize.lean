import ThetaSize
import WittOrientation

/-! Geometric realization for regular odd orders prime to the characteristic. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

omit [Fact p.Prime] in
theorem order_lower (hp : 8100 < p) (hr : regular p a b)
    {m : ℕ} (he : order p a b = m) : 9*p^2 < 10*m := by
  obtain ⟨_,_,hl,_,hu,_,_⟩ := hr
  have hp' : (8100:ℝ) < p := by exact_mod_cast hp
  have hb : -(4*(p:ℝ)) ≤ b := by
    nlinarith [mul_nonneg (abs_nonneg (a:ℝ)) (Real.sqrt_nonneg p)]
  have ha : 20*(a:ℝ) ≤ p := by nlinarith
  have hh : ((p:ℝ)+1)^2-a*((p:ℝ)+1)+b = m := by unfold order at he; exact_mod_cast he
  have ht : 9*(p:ℝ)^2 < 10*m := by
    nlinarith [mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (p:ℝ)+1)]
  exact_mod_cast ht

theorem exact_order (q : ZMod p) [Fact (¬ IsSquare q)] (hp : 8100 < p)
    (hr : regular p a b) {m : ℕ} (he : order p a b = m) (ho : Odd m) (hn : ¬ p ∣ m) :
    Nat.card (Reduced D.model) = m := by
  have : Finite D.fixed := D.finite_fixed q
  rw [D.fixed_reduced q]
  exact Nat.eq_of_dvd_of_lt_two_mul Nat.card_pos.ne' (D.order_dvd hp hr he ho hn) (by
    have := D.fixed_bound q hp
    have := order_lower hp hr he
    omega)

theorem normalized (hp : 8100 < p) (hr : regular p a b) (hb : Odd b)
    {c : CMRoots p a b} (d : Witt.Choice c) : Nonempty (Normalized c d.value) := by
  have hu : (b:ZMod p) ≠ 0 := mt (CharP.intCast_eq_zero_iff (ZMod p) p _).mp hr.2.1
  have h : Ordinary c d.value :=
    ⟨(Fact.out : p.Prime).odd_of_ne_two (by omega),hr.1,hb,hu,d.uniformizer,
      by rw [← c.first]; exact d.y,by rw [← c.second]; exact d.v⟩
  obtain ⟨f,hf⟩ := h.seed
  exact ⟨⟨f,hf,by omega⟩⟩

theorem realize (hp : 8100 < p) (hr : regular p a b) (hb : Odd b) {m : ℕ}
    (he : order p a b = m) (ho : Odd m) (hn : ¬ p ∣ m) :
    ∃ f : Pol p, f.natDegree = 5 ∧ Squarefree f ∧ Nat.card (Reduced f) = m := by
  obtain ⟨c⟩ := cm_roots hr
  obtain ⟨d⟩ := Witt.oriented c hr
  obtain ⟨D⟩ := normalized hp hr hb d
  obtain ⟨q,hq⟩ := FiniteField.exists_nonsquare (F:=ZMod p)
    (by rw [ringChar.eq (ZMod p) p]; omega)
  let : Fact (¬ IsSquare q) := ⟨hq⟩
  exact ⟨D.model,D.model_degree,D.model_squarefree,D.exact_order q hp hr he ho hn⟩

#print axioms realize

end Normalized
end CDHDLog.HyperII.Series
