import Analytics

/-! A direct Euler summation estimate for the pole-removed zeta function.
We need the bound only on Re s ≥ 1/2. -/
noncomputable section
namespace CDHDLog.Strip
open Filter MeasureTheory Asymptotics Set
open scoped Topology

def saw (x : ℝ) : ℂ := ((x - ⌊x⌋₊ : ℝ) : ℂ)
def cut : ℝ → ℂ := (Ioi (1:ℝ)).indicator saw

theorem saw_small {x : ℝ} (hx : 0 ≤ x) : ‖saw x‖ ≤ 1 := by
  rw [saw,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hx))]
  linarith [Nat.lt_floor_add_one x]

theorem cut_small (x : ℝ) : ‖cut x‖ ≤ 1 := by
  by_cases hx : 1 < x
  · rw [cut,indicator_of_mem (mem_Ioi.mpr hx)]
    exact saw_small (by linarith)
  · rw [cut,indicator_of_notMem (mt mem_Ioi.mp hx),norm_zero]
    norm_num

theorem saw_meas : Measurable saw := by unfold saw; fun_prop

theorem cut_local : LocallyIntegrableOn cut (Ioi 0) := by
  apply LocallyIntegrable.locallyIntegrableOn
  apply (locallyIntegrable_const (1:ℝ)).mono (saw_meas.indicator measurableSet_Ioi).aestronglyMeasurable
  exact Eventually.of_forall fun x => by simpa [cut] using cut_small x

def remainder (s : ℂ) := mellin cut (-s)

theorem remainder_diff {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ remainder s := by
  have ht : cut =O[atTop] (fun x : ℝ => x ^ (-(0:ℝ))) := by
    apply isBigO_of_le
    intro x
    simpa using cut_small x
  have hb : cut =O[𝓝[>] 0] (fun x : ℝ => x ^ (-(-s.re-1))) := by
    refine (isBigO_zero _ _).congr' ?_ (Filter.EventuallyEq.rfl)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with x hx
    exact (indicator_of_notMem (s := Ioi (1:ℝ)) (a := x)
      (by change ¬1 < x; exact (show x < 1 from hx).not_gt) saw).symm
  have h := mellin_differentiableAt_of_isBigO_rpow (s := -s) cut_local ht
    (by simpa) hb (by rw [Complex.neg_re]; linarith)
  exact h.comp s (differentiableAt_id.neg)

theorem remainder_eq (s : ℂ) :
    remainder s = ∫ x : ℝ in Ioi 1, saw x * (x:ℂ)^(-(s+1)) := by
  unfold remainder mellin
  have he : (fun x : ℝ => (x:ℂ)^(-s-1) • cut x) =
      (Ioi (1:ℝ)).indicator (fun x : ℝ => saw x * (x:ℂ)^(-(s+1))) := by
    funext x
    by_cases h : x ∈ Ioi (1:ℝ)
    · simp [cut,h,smul_eq_mul,neg_add_rev,sub_eq_add_neg,add_comm,mul_comm]
    · simp [cut,h]
  rw [he,setIntegral_indicator measurableSet_Ioi,inter_eq_right.mpr (Ioi_subset_Ioi (by norm_num))]

theorem rem_integrable {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ => saw x * (x:ℂ)^(-(s+1))) (Ioi 1) := by
  have hh : (-(s+1)).re < -1 := by simp; linarith
  apply (integrableOn_Ioi_cpow_of_lt hh (by norm_num : (0:ℝ) < 1)).bdd_mul
    saw_meas.aestronglyMeasurable (c := 1)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  exact saw_small (zero_le_one.trans (mem_Ioi.mp hx).le)

theorem remainder_bound {s : ℂ} (hs : 1/2 ≤ s.re) : ‖remainder s‖ ≤ 2 := by
  rw [remainder_eq]
  have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : (-3:ℝ)/2 < -1) (by norm_num : (0:ℝ) < 1)
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ x : ℝ in Ioi 1, x ^ ((-3:ℝ)/2) := by
      refine integral_mono_ae (rem_integrable (by linarith : 0 < s.re)).norm hi ?_
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
      have hh := mem_Ioi.mp hx
      have hp : 0 < x := by linarith
      rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hp]
      refine (mul_le_of_le_one_left (by positivity) (saw_small hp.le)).trans ?_
      exact Real.rpow_le_rpow_of_exponent_le hh.le (by simp; linarith)
    _ = _ := by
      rw [integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
      norm_num

#print axioms remainder_bound
end CDHDLog.Strip
