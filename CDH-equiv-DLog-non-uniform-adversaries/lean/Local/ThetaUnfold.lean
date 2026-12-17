import ThetaAverage

/-! Unfolding translates of the unit square and grouping finitely many cosets. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

open MeasureTheory Set

theorem boxes {g : R2 → ℂ} (hg : Integrable g) :
    HasSum (fun m : Z => avg (fun q => g (q+castZ m))) (∫ x, g x) := by
  let I (n : ℤ) := Ioc ((0:ℝ)+n) (0+n+1)
  let s (m : Z) := I m.1 ×ˢ I m.2
  have hd : Pairwise (Function.onFun Disjoint s) := by
    intro m n h
    apply Set.disjoint_prod.mpr
    by_cases h₁ : m.1 = n.1
    · exact Or.inr (pairwise_disjoint_Ioc_add_intCast (0:ℝ) (fun h₂ => h (Prod.ext h₁ h₂)))
    · exact Or.inl (pairwise_disjoint_Ioc_add_intCast (0:ℝ) h₁)
  have he (m : Z) : (fun x => x+castZ m) ⁻¹' s m = box := by
    ext x; simp [s,I,box,castZ]; grind
  have hi (m : Z) : avg (fun x => g (x+castZ m)) = ∫ x in s m, g x := by
    rw [avg,← he m]
    exact (measurePreserving_add_right volume _).setIntegral_preimage_emb
      (measurableEmbedding_addRight _) g _
  have hu : ⋃ m, s m = univ :=
    (Set.iUnion_prod I I).trans (by unfold I; rw [iUnion_Ioc_add_intCast,univ_prod_univ])
  have hh := hasSum_integral_iUnion (fun _ => measurableSet_Ioc.prod measurableSet_Ioc)
    hd hg.integrableOn
  simp_rw [hi]
  rwa [hu,setIntegral_univ] at hh

theorem boxes_shift {g : R2 → ℂ} (hg : Integrable g) (u : R2) :
    HasSum (fun m : Z => avg (fun q => g (q+(u+castZ m)))) (∫ x, g x) := by
  have hh := boxes (hg.comp_add_right u)
  simp_rw [integral_add_right_eq_self,add_assoc,add_comm (castZ _)] at hh
  exact hh

theorem coset_sum {ι : Type} [Fintype ι] (g : ι × Z → ℂ) (G : ι → ℂ)
    (h : ∀ i, HasSum (fun k => g (i,k)) (G i)) : ∑' x, g x = ∑ i, G i := by
  have hs : Summable g := by
    apply Summable.of_norm
    apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
    exact ⟨fun i => (h i).summable.norm,(hasSum_fintype _).summable⟩
  rw [hs.tsum_prod,tsum_fintype]
  exact Finset.sum_congr rfl fun i _ => (h i).tsum_eq

#print axioms boxes_shift
end CDHDLog.HyperII.Series
