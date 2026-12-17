import ThetaTranslation

/-! The sixteen theta coordinates, their parity and Frobenius law. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

def coord (t : T2) := D.g (node c t)

theorem g_rel {s t : Plane} (h : Rel c s t) :
    ∃ k : Res v, k ≠ 0 ∧ ∀ x, D.g s x = k * D.g t x := by
  obtain ⟨l,rfl⟩ := h
  refine ⟨_,mul_ne_zero (chi_ne v c t (lat c l)) (sg_ne v a l),fun x => ?_⟩
  rw [g,← add_assoc,D.th_period,g,chi_add,chi_add,chi_swap v c (lat c l) x]
  field_simp

@[simp] theorem coord_zero (x : Plane) : D.coord 0 x = D.th x := by simp [coord,g]

theorem coord_sq (t : T2) (x : Plane) :
    D.K x (node c t) = paritySign v t * D.coord t x ^ 2 := by
  rw [node,D.g_sq,parity_sign v D.seed.ord.ha,parity_lift]; rfl

theorem coord_ne (t : T2) (x : Plane) : D.coord t x ≠ 0 ↔ D.K x (node c t) ≠ 0 := by
  simp [D.coord_sq]

theorem coord_node (t u : T2) : D.coord t (node c u) ≠ 0 ↔ color (u+t) = 1 :=
  (D.coord_ne _ _).trans (D.k_nodes _ _)

theorem coord_neg (t : T2) (x : Plane) :
    D.coord t (-x) = -paritySign v t * D.coord t x := by
  let l := lift2 t
  have he : -x+mid c l = -(x+mid c l)+lat c l := by
    conv_rhs => rhs; rw [← mid_plus c l]
    abel
  have h : chi v c (mid c l) (-x) * chi v c (-(x+mid c l)) (lat c l) =
      chi v c (mid c l) x := by
    rw [← mid_plus,chi_neg',chi_neg,chi_add,chi_add',chi_add',chi_self,chi_swap v c x]
    field_simp
  change chi v c (mid c l) (-x)*D.th (-x+mid c l) =
    -paritySign v t * (chi v c (mid c l) x*D.th (x+mid c l))
  rw [he,D.th_period,D.th_neg,parity_sign v D.seed.ord.ha,show parity l = t from parity_lift t,
    ← h]; ring

theorem coord_f (t : T2) :
    ∃ k : Res v, k ≠ 0 ∧ ∀ x, D.coord (rot t) (frob c x) = k * D.coord t x ^ p := by
  obtain ⟨j,hj,h⟩ := D.th_f
  obtain ⟨k,hk,h'⟩ := D.g_rel
    (Rel.f_node D.seed.ord.ha D.seed.ord.hp D.seed.ord.hb t).symm
  refine ⟨_,mul_ne_zero hk hj,fun x => ?_⟩
  rw [coord,h',g,← map_add,h,chi_f,coord,g,mul_pow]
  ring

theorem coord_shift (x : Plane) (t u : T2) :
    D.coord t (x+node c u) ≠ 0 ↔ D.coord (u+t) x ≠ 0 := by
  simp [coord,g,add_assoc]
  exact D.rel_th ((Rel.refl c x).add (node_sum c _ _))

#print axioms coord_neg
#print axioms coord_f

end Normalized
end CDHDLog.HyperII.Series
