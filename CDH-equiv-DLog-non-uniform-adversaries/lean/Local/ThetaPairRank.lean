import ThetaPairSigns

/-! Products with fixed total characteristic are translates of level two. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

theorem node_sub (d t : T2) : Rel c (node c (d+t)) (node c d - node c t) := by
  apply (node_sum c d t).symm.trans
  exact ⟨lift2 t,by rw [← mid_plus,← show node c t = mid c (lift2 t) by rfl]; abel⟩

theorem pairAt_translate (d t : T2) :
    ∃ k : Res v, k ≠ 0 ∧ ∀ x, D.pairAt d t x =
      k * chi v c (node c d) x * D.K (node c t-half (node c d)) (x+half (node c d)) := by
  obtain ⟨k,hk,h⟩ := D.g_rel (node_sub d t)
  refine ⟨-k,neg_ne_zero.mpr hk,fun x => ?_⟩
  rw [pairAt,coord,coord,h,g,g,D.k_swap,K,
    show x+half (node c d)+(node c t-half (node c d)) = x+node c t by abel,
    show x+half (node c d)-(node c t-half (node c d)) = x+(node c d-node c t) by
      conv_rhs => rhs; lhs; rw [← half_plus (node c d)]
      abel,chi_sub]
  field_simp

theorem pairAt_depend (d : T2) (t : Fin 5 → T2) :
    ∃ A : Fin 5 → Res v, (∀ x, ∑ i, A i * D.pairAt d (t i) x = 0) ∧ ∃ i, A i ≠ 0 := by
  choose k hk h using fun i => D.pairAt_translate d (t i)
  obtain ⟨u,hu,i,hi⟩ := D.k_depend (fun i => node c (t i)-half (node c d)) (by simp)
  refine ⟨fun i => u i / k i,fun x => ?_,i,div_ne_zero hi (hk _)⟩
  calc
    _ = chi v c (node c d) x * ∑ i, u i * D.K (node c (t i)-half (node c d))
        (x+half (node c d)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [h]
      field_simp [hk]
    _ = 0 := by rw [hu,mul_zero]

theorem pairAt_twice {d u t : T2} (hd : d ≠ 0) (hu : alt 1 d u = 0)
    (ht : alt 1 d t = 0) :
    ∃ a b e : Res v, (∀ x, a*D.pairAt d 0 x+b*D.pairAt d u x+e*D.pairAt d t x = 0) ∧
      (a ≠ 0 ∨ b ≠ 0 ∨ e ≠ 0) := by
  obtain ⟨r,s,w,hr,hs,hw,hw',hn⟩ := other_parity d hd
  obtain ⟨A,hA,hne⟩ := D.pairAt_depend d ![0,u,t,r,s]
  have h (x : Plane) : A 0 * D.pairAt d 0 x + A 1 * D.pairAt d u x + A 2 * D.pairAt d t x
      + A 3 * D.pairAt d r x + A 4 * D.pairAt d s x = 0 := by
    simpa [Fin.sum_univ_succ,← add_assoc] using hA x
  have he (x : Plane) :
      A 0 * D.pairAt d 0 x + A 1 * D.pairAt d u x + A 2 * D.pairAt d t x = 0 := by
    have hh := h (-x)
    simp only [D.pairAt_neg,eta,hu,ht,hr,hs,show alt 1 d 0 = 0 by simp [alt],
      ite_true,ite_false] at hh
    apply mul_left_cancel₀ (mul_ne_zero D.two_ne (paritySign_ne v d))
    rw [mul_zero]
    linear_combination paritySign v d * h x + hh
  refine ⟨A 0,A 1,A 2,he,?_⟩
  have h₃ : A 3 = 0 := by
    have hn' := not_ne_iff.mp (mt (D.pairAt_node d s w).mp hn)
    simpa [he,hn',(D.pairAt_node d r w).mpr ⟨hw,hw'⟩] using h (node c w)
  obtain ⟨x,hx⟩ := D.pairAt_some d s
  have h₄ : A 4 = 0 := by simpa [he,h₃,hx] using h x
  by_contra! h'
  obtain ⟨i,hi⟩ := hne
  fin_cases i <;> first | exact hi h'.1 | exact hi h'.2.1 | exact hi h'.2.2 | exact hi h₃ | exact hi h₄

#print axioms pairAt_twice

end Normalized
end CDHDLog.HyperII.Series
