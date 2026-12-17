import ThetaRotationLaw

/-! The semilinear action of Frobenius on the parameter and ordinate. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

theorem ordY_f : ∃ k : Res v, k ≠ 0 ∧ ∀ x, D.ordY (frob c x) = k * D.ordY x ^ p := by
  choose k hk h using fun j => D.piece_f (next_ne j)
  refine ⟨∏ j, k j,Finset.prod_ne_zero_iff.mpr (fun j _ => hk j),fun x => ?_⟩
  have he := Equiv.prod_comp (Equiv.addRight (1:Five)) fun j => D.piece (j+1) j (frob c x)
  change ∏ j : Five, D.piece (j+1+1) (j+1) (frob c x) = D.ordY (frob c x) at he
  rw [← he]
  simp only [h,Finset.prod_mul_distrib,Finset.prod_pow,ordY]

variable {i j : Five} {x : Plane}

theorem L_f (hn : D.L i x ≠ 0) : D.L (i+1) (frob c x) ≠ 0 := by
  obtain ⟨k,hk,h⟩ := D.inf_f i
  simp only [L,lin] at hn ⊢
  rw [h]
  exact pow_ne_zero _ (mul_ne_zero hk (pow_ne_zero _ (mt sq_eq_zero_iff.mpr hn)))

theorem valX_f_aux (hij : i ≠ j) : ∃ k : Res v, k ≠ 0 ∧
    ∀ x, D.Affine x → D.L i x ≠ 0 →
      D.valX (j+1) (frob c x) = k * D.valX j x ^ p := by
  obtain ⟨a,ha,h⟩ := D.piece_f hij
  refine ⟨_,pow_ne_zero 2 ha,fun x hx hn => ?_⟩
  rw [← D.piece_sq (mt add_right_cancel hij) ((D.affine_f x).mpr hx) (D.L_f hn),
    h,mul_pow,pow_right_comm,D.piece_sq hij hx hn]

theorem valX_f (j : Five) : ∃ k : Res v, k ≠ 0 ∧ ∀ x, D.Affine x →
    D.valX (j+1) (frob c x) = k * D.valX j x ^ p := by
  have he (i : Five) (hij : i ≠ j) : D.valX (j+1) (frob c D.basePt) ≠ 0 ∧
      ∀ x, D.Affine x → D.L i x ≠ 0 →
        D.valX (j+1) (frob c x) = D.valX (j+1) (frob c D.basePt) * D.valX j x ^ p := by
    obtain ⟨k,hk,h⟩ := D.valX_f_aux hij
    have hu := h _ D.affine_base (by simp)
    rw [D.valX_base,one_pow,mul_one] at hu
    rw [hu]; exact ⟨hk,h⟩
  refine ⟨_,(he _ (next_ne j)).1,fun x hx => ?_⟩
  obtain ⟨i,hij,_,hn⟩ := D.choose_line hx j j
  exact (he i hij).2 x hx hn

theorem param_f : ∃ u v' : Res v, u ≠ 0 ∧ ∀ x, D.Affine x →
    D.param (frob c x) = u * D.param x ^ p + v' := by
  obtain ⟨k,hk,h⟩ := D.valX_f 0
  refine ⟨_,D.root 1,div_ne_zero hk (D.slope_ne 1),fun x hx => ?_⟩
  have he := h x hx
  rw [zero_add,D.valX_line ((D.affine_f x).mpr hx) 1] at he
  rw [← sub_eq_iff_eq_add,div_mul_eq_mul_div,eq_div_iff (D.slope_ne _),mul_comm]
  exact he

#print axioms param_f
#print axioms ordY_f

end Normalized
end CDHDLog.HyperII.Series
