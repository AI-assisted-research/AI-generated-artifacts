import High

/-! Weighted integrals for the §3.2 frequency estimates. -/
noncomputable section
namespace CDHDLog.LocalMass
open Filter MeasureTheory Real
open scoped FourierTransform

theorem κ_le (u : ℝ) : κ u ≤ 1 := by
  apply pow_le_one₀ (norm_nonneg _)
  unfold kernel
  rw [Real.fourier_eq']
  apply (norm_integral_le_integral_norm _).trans
  apply le_trans _ W_density.2.1.le
  apply integral_mono_of_nonneg
  · exact Eventually.of_forall fun _ => norm_nonneg _
  · exact test.integrable_normed
  · filter_upwards with x
    rw [smul_eq_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
    change ‖(W x:ℂ)‖ ≤ W x
    simp [abs_of_nonneg (W_density.1 _)]

theorem κ_total : (∫ u, κ u) ≤ 1 := by
  have hh := κ_invert 0 0
  simp only [phase,Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul,zero_div,
    integral_complex_ofReal,Complex.ofReal_inj] at hh
  exact hh.le.trans (P_le _)

theorem ν_abs (L u : ℝ) : |ν L u| = 4 * π * |u| / delta L := by
  have h : 0 < delta L := by unfold delta; positivity
  unfold ν freq
  rw [abs_mul,abs_div,abs_mul,abs_of_pos h,abs_of_pos (by positivity : 0 < 2*π),
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  ring

theorem phi_cont (L : ℝ) : Continuous (fun u => phi w₀ (Y L) (ν L u)) := by
  simp_rw [← sum_z density]
  unfold z phase ν freq
  fun_prop

theorem F_cont (L : ℝ) : Continuous (fun u => F w₀ L (ν L u)) := by
  unfold F phase ν freq
  fun_prop

variable {L : ℝ}

theorem F_int (h : Approx L) : Integrable fun u => F w₀ L (ν L u) * (κ u:ℂ) :=
  κ_int.ofReal.bdd_mul (F_cont _).aestronglyMeasurable
    (Eventually.of_forall fun _ => norm_F density h.pos _)

theorem F_re (h : Approx L) :
    (∫ u, F w₀ L (ν L u) * (κ u:ℂ)).re = ∫ u, (F w₀ L (ν L u)).re * κ u := by
  change RCLike.re (∫ u, F w₀ L (ν L u) * (κ u:ℂ)) = _
  rw [← integral_re (F_int h)]
  apply integral_congr_ae
  filter_upwards with u
  exact Complex.re_mul_ofReal _ _

theorem F_re_int (h : Approx L) : Integrable fun u => (F w₀ L (ν L u)).re * κ u := by
  apply κ_int.bdd_mul (Complex.continuous_re.comp (F_cont L)).aestronglyMeasurable (c := 1)
  exact Eventually.of_forall fun u => by
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (norm_F density h.pos _)

theorem moment_int (h : Approx L) (n : ℕ) :
    Integrable fun u => ‖phi w₀ (Y L) (ν L u)‖^n * κ u := by
  apply κ_int.bdd_mul ((phi_cont L).norm.pow n).aestronglyMeasurable (c := 1)
  exact Eventually.of_forall fun u => by
    rw [Real.norm_eq_abs,Pi.pow_apply,abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact pow_le_one₀ (norm_nonneg _) (h.norm_phi _)

theorem majorant_eq (L u : ℝ) :
    majorant L (ν L u) * κ u =
    rate L (7/8)^(k L - 2*order L) *
    (2^(2*order L) * (‖phi w₀ (Y L) (ν L u)‖^(2*order L) * κ u) +
      rate L (23/8)^order L * κ u) := by
  unfold majorant
  rw [mul_pow]
  ring

theorem majorant_int (h : Approx L) : Integrable fun u => majorant L (ν L u) * κ u := by
  simp_rw [majorant_eq]
  exact (((moment_int h _).const_mul _).add (κ_int.const_mul _)).const_mul _

theorem majorant_bound (r : Regular L) (h : Approx L)
    (h16 : 16 * rate L (47/16) ≤ rate L (23/8)) :
    (∫ u, majorant L (ν L u) * κ u) ≤ 8 * delta L * rate L 2 := by
  simp_rw [majorant_eq]
  rw [integral_const_mul,integral_add ((moment_int h _).const_mul _) (κ_int.const_mul _),
    integral_const_mul,integral_const_mul]
  have hu := moment r (order_le L) density h.pos (rate_pos _ _).le h.atom
  have hh := (mul_le_mul_of_nonneg_left hu
    (show (0:ℝ) ≤ 2 ^ (2*order L) by positivity)).trans (moment_cost r h16)
  have he := mul_le_of_le_one_right (pow_nonneg (rate_pos L (23/8)).le (order L)) κ_total
  have ht := mul_le_mul_of_nonneg_left (add_le_add hh he)
    (pow_nonneg (rate_pos L (7/8)).le (k L-2*order L))
  unfold delta
  linarith [saved r]

def box (R : ℝ) : ℝ → ℝ := (Set.Icc (-R) R).indicator 1

theorem box_int (R : ℝ) : Integrable (box R) :=
  (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))

theorem box_in {R u : ℝ} (h : |u| ≤ R) : box R u = 1 :=
  Set.indicator_of_mem (s := Set.Icc (-R) R) (a := u) (abs_le.mp h : u ∈ Set.Icc (-R) R) _

theorem box_out {R u : ℝ} (h : R < |u|) : box R u = 0 :=
  Set.indicator_of_notMem (s := Set.Icc (-R) R) (a := u) (fun hu => h.not_ge (abs_le.mpr hu)) _

theorem box_nonneg (R u : ℝ) : 0 ≤ box R u := by
  rcases le_or_gt |u| R with h | h
  · rw [box_in h]; norm_num
  · exact (box_out h).ge

theorem box_total {R : ℝ} (h : 0 ≤ R) : (∫ u, box R u) = 2*R := by
  unfold box
  rw [integral_indicator_one measurableSet_Icc,Real.volume_real_Icc,max_eq_left (by linarith)]
  ring

#print axioms majorant_bound
end CDHDLog.LocalMass
