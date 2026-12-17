import ThetaSquares

/-! Ten generators for quadratic polynomials on the Kummer coordinates. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

abbrev Dual (v : Valuation ℂ Γ) := (Plane → Res v) →ₗ[Res v] Res v
abbrev Pair4 := {q : Fin 4 × Fin 4 // q.1 ≤ q.2}

theorem size_pair : Fintype.card Pair4 = 10 := by decide

theorem spanning_rows : ∃ f : Fin 4 → Plane, ∀ w, ∃ d : Fin 4 → Res v,
    D.K w = ∑ i, d i • D.K (f i) := by
  obtain ⟨t,ht⟩ := D.k_some 0
  have hz : D.K (node c t) 0 ≠ 0 := by rw [D.k_swap]; exact neg_ne_zero.mpr ht
  let x := node c (slot 0)
  let y := node c (slot 1)
  have hx : D.Cut x := (D.cut_node _).mpr (slot_color _)
  have hy : D.Cut y := (D.cut_node _).mpr (slot_color _)
  have he : D.K x y ≠ 0 := (D.k_nodes _ _).mpr (slot_pair (by decide))
  refine ⟨![0,x,y,node c t],fun w => ?_⟩
  obtain ⟨a,b,d,e,h⟩ := D.four_span hx hy he hz w
  refine ⟨![a,b,d,e],funext fun z => ?_⟩
  simpa [Fin.sum_univ_succ,← add_assoc] using h z

def frame : Fin 4 → Plane := D.spanning_rows.choose
def monomial (x y : Plane) (L : Dual v) := L (D.K x) * L (D.K y)
def generator (q : Pair4) := D.monomial (D.frame q.val.1) (D.frame q.val.2)
def quadrics : Submodule (Res v) (Dual v → Res v) :=
  Submodule.span (Res v) (Set.range D.generator)

instance : Module.Finite (Res v) D.quadrics :=
  Module.Finite.span_of_finite _ (Set.finite_range D.generator)

theorem quad_dim : Module.finrank (Res v) D.quadrics ≤ 10 :=
  (finrank_range_le_card (R:=Res v) D.generator).trans_eq size_pair

theorem pair_mem (i j : Fin 4) : D.monomial (D.frame i) (D.frame j) ∈ D.quadrics := by
  apply Submodule.subset_span
  rcases le_total i j with h|h
  · exact ⟨⟨(i,j),h⟩,rfl⟩
  · refine ⟨⟨(j,i),h⟩,funext fun L => ?_⟩
    exact mul_comm _ _

theorem mono_mem (x y : Plane) : D.monomial x y ∈ D.quadrics := by
  obtain ⟨u,hu⟩ : ∃ d : Fin 4 → Res v, D.K x = ∑ i, d i • D.K (D.frame i) :=
    D.spanning_rows.choose_spec x
  obtain ⟨w,hw⟩ : ∃ d : Fin 4 → Res v, D.K y = ∑ i, d i • D.K (D.frame i) :=
    D.spanning_rows.choose_spec y
  have he : D.monomial x y = ∑ i, ∑ j, (u i * w j) • D.monomial (D.frame i) (D.frame j) := by
    funext L
    simp only [monomial,hu,hw,map_sum,map_smul,Pi.smul_apply,smul_eq_mul,
      Finset.sum_apply,Finset.sum_mul]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [he]
  exact D.quadrics.sum_mem fun i _ => D.quadrics.sum_mem fun j _ =>
    D.quadrics.smul_mem _ (D.pair_mem i j)

#print axioms mono_mem

end Normalized
end CDHDLog.HyperII.Series
