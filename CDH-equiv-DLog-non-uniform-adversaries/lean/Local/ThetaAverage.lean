import ThetaSeries

/-! Termwise integration on a fundamental square. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

open MeasureTheory Set

theorem box_meas : MeasurableSet box := measurableSet_Ioc.prod measurableSet_Ioc
theorem box_vol : volume box = 1 := by
  change (volume.prod volume) (Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1) = _
  rw [Measure.prod_prod]; simp

theorem avg_tsum {ι : Type} [Countable ι] (g : ι → R2 → ℂ) (hc : ∀ i, Continuous (g i))
    {u : ι → ℝ} (hu : Summable u) (he : ∀ i x, x ∈ box → ‖g i x‖ ≤ u i) :
    avg (fun x => ∑' i, g i x) = ∑' i, avg (g i) := by
  refine (integral_tsum_of_summable_integral_norm
    (μ := volume.restrict box) (F := g) (fun i => box_int (hc i)) ?_).symm
  apply hu.of_nonneg_of_le (fun i => integral_nonneg (fun _ => norm_nonneg _))
  intro i
  have hh := setIntegral_mono_on (box_int (hc i)).norm
    (integrableOn_const (C := u i) (by rw [box_vol]; simp)) box_meas (he i)
  simpa only [setIntegral_const,measureReal_def,box_vol,ENNReal.toReal_one,one_smul] using hh

theorem avg_normal {ι : Type} [Countable ι] {g : ι → Plane → ℂ} (hg : Normal g)
    (hc : ∀ i, Continuous (g i)) {z : R2 → Plane} {a : R2 → ℂ}
    (hz : Continuous z) (ha : Continuous a) :
    avg (fun x => a x * ∑' i, g i (z x)) = ∑' i, avg (fun x => a x * g i (z x)) := by
  let S : Set R2 := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
  have hs : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have he : box ⊆ S := prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  obtain ⟨R,hR⟩ := hs.exists_bound_of_continuousOn hz.continuousOn
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn ha.continuousOn
  obtain ⟨u,hu,h⟩ := hg R
  simp_rw [← tsum_mul_left]
  refine avg_tsum (fun i x => a x * g i (z x)) (fun i => ha.mul ((hc i).comp hz))
    (hu.mul_left B) (fun i x hx => ?_)
  rw [norm_mul]
  exact mul_le_mul (hB x (he hx)) (h i _ (hR x (he hx))) (norm_nonneg _)
    ((norm_nonneg _).trans (hB x (he hx)))

theorem pair_surj (a : ℝ) {r : R2} (hr : r ≠ 0) (t : ℝ) :
    ∃ q, pair a r q = t := by
  by_cases h : r.2 = 0
  · have h₁ : r.1 ≠ 0 := fun h' => hr (Prod.ext h' h)
    exact ⟨(0,t/r.1),by simp [pair,h]; field_simp⟩
  · exact ⟨(t/r.2,0),by simp [pair]; field_simp⟩

theorem castZ_inj : Function.Injective castZ := by
  rintro ⟨x,y⟩ ⟨u,v⟩ he; simpa [castZ] using he

theorem avg_orthogonal (a : ℤ) {m : Z} (hm : m ≠ 0) :
    avg (fun q => phase (2*pair (a:ℝ) (castZ m) q)) = 0 := by
  let g (q : R2) := phase (2*pair (a:ℝ) (castZ m) q)
  have hc : Continuous g := by unfold g phase ray pair; fun_prop
  have ht (x u : R2) : g (x+u) = g u * g x := by
    unfold g; rw [pair_add',mul_add,phase_add,mul_comm]
  have hp (x : R2) (l : Z) : g (x+castZ l) = g x := by
    rw [ht,show g (castZ l) = 1 by
      unfold g; rw [cast_pair,phase_one_iff]; exact ⟨_,rfl⟩,one_mul]
  obtain ⟨u,hu⟩ := pair_surj (a:ℝ) (r := castZ m)
    (fun h => hm (castZ_inj (h.trans (map_zero castZ).symm))) (1/2)
  have he := avg_shift hc hp u
  simp_rw [ht,avg_mul] at he
  have hu' : g u = -1 := by
    unfold g; rw [hu]; norm_num
    simpa using phase_int 1
  rw [hu'] at he
  change avg g = _
  linear_combination -he/2

#print axioms avg_normal
variable {p : ℕ} [Fact p.Prime] {a b : ℤ} (c : CMRoots p a b)

def charAt (a : ℤ) (n : ℕ) (q : R2) := phase (-(n:ℝ)*pair (a:ℝ) d q)

theorem term_hor (n : ℕ) (q : R2) (m : Z) :
    charAt a n q * term c m (hor c ((n:ℝ) • q)) =
    term c m 0 * phase (2*pair (a:ℝ) (castZ (n • m)) q) := by
  have he := harm_hor c (mode 1 m) ((n:ℝ) • q) 0
  rw [zero_add] at he
  rw [term,he,← mul_assoc,mul_comm (harm _ _ _),charAt,← phase_add,
    map_nsmul,← Nat.cast_smul_eq_nsmul ℝ]
  congr 2; simp; ring

theorem theta_average (n : ℕ) (hn : 0 < n) :
    avg (fun q => charAt a n q * theta c (hor c ((n:ℝ) • q))) = term c 0 0 := by
  simp only [theta,twist_hor,one_mul]
  have hc : Continuous (fun q => hor c ((n:ℝ) • q)) :=
    (hor c).continuous_of_finiteDimensional.comp (by fun_prop)
  rw [avg_normal (term_normal c) (fun m => (term_diff c m).continuous)
    hc (by unfold charAt phase ray pair; fun_prop)]
  simp_rw [term_hor,avg_mul]
  rw [tsum_eq_single 0]
  · simp [avg_const]
  · intro m hm
    rw [avg_orthogonal a (by
      intro h; exact hm ((smul_eq_zero.mp h).resolve_left hn.ne')),mul_zero]

theorem term_ne (m : Z) (z : Plane) : term c m z ≠ 0 := ray_ne _

theorem theta_ne : theta c ≠ 0 := by
  intro h
  have hh := theta_average c 1 zero_lt_one
  rw [h] at hh
  exact term_ne c 0 0 (by simpa [avg_zero] using hh.symm)

#print axioms theta_ne

end CDHDLog.HyperII.Series
