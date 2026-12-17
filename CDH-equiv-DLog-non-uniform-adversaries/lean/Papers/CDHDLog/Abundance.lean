import Powers

/-! Proposition 2, conditional only on RH as specified in Analytics.
The smoothed transform was shifted to the fixed line Re s = 33/64.
This gives a weaker error exponent than the manuscript's Lemma 3. -/
noncomputable section
namespace CDHDLog
open Filter MeasureTheory Finset Real LocalMass

namespace Strip

theorem V_zero (b : ℝ) : ∑' n, V b 0 n = (Z w₀ (exp b) : ℂ) := by
  have he (n : ℕ) : V b 0 n = (weight w₀ (exp b) n : ℂ) := by simp [V,phase]
  have hw (n : ℕ) (hn : n ∉ supportRange b) : weight w₀ (exp b) n = 0 :=
    Complex.ofReal_eq_zero.mp ((he n).symm.trans (V_out 0 hn))
  rw [tsum_eq_sum (s := supportRange b) (fun n hn => V_out 0 hn),Z,tsum_eq_sum hw,Complex.ofReal_sum]
  exact sum_congr rfl fun n _ => he n

theorem psi_zero : psi w₀ 0 = 1 := by
  simp [psi,phase,integral_complex_ofReal,density.mass]

theorem V_phi {b : ℝ} (hz : 0 < Z w₀ (exp b)) (t : ℝ) :
    ∑' n, V b t n = (Z w₀ (exp b):ℂ) * phi w₀ (exp b) t := by
  unfold phi
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hn := Complex.ofReal_ne_zero.mpr hz.ne'
  rw [V,Complex.ofReal_div,← mul_assoc,mul_div_cancel₀ _ hn]

theorem normalize {C b t : ℝ} (hc : 0 < C) (hb : 4 < b) (hz : 99/100 ≤ Z w₀ (exp b))
    (hf : ∀ t : ℝ, ‖(∑' n, V b t n) - psi w₀ t‖ ≤ C * width t * exp (-(31/64) * b)) :
    ‖phi w₀ (exp b) t - psi w₀ t‖ ≤ 4*C * err (exp b) t * rate (exp b) (31/64) := by
  have hp : 0 < Z w₀ (exp b) := by linarith
  have ht := hf t
  rw [V_phi hp] at ht
  have h0 := hf 0
  rw [V_zero,psi_zero] at h0
  have h1 : width 0 ≤ width t := by
    unfold width
    rw [abs_zero,add_zero]
    exact add_le_add_right (log_le_log (by norm_num) (by linarith [abs_nonneg t])) _
  have h2 : width t ≤ err (exp b) t := by
    unfold width err
    rw [log_exp]
    nlinarith
  let z : ℂ := Z w₀ (exp b)
  let a := phi w₀ (exp b) t
  let p := psi w₀ t
  have hu : ‖z * (a-p)‖ ≤ ‖z*a-p‖ + ‖z-1‖ := by
    rw [show z*(a-p) = (z*a-p) - (z-1)*p by ring]
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    exact add_le_add_right (mul_le_of_le_one_right (norm_nonneg _) (norm_psi t)) _
  have hzn : ‖z‖ = Z w₀ (exp b) := by
    unfold z
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  rw [norm_mul,hzn] at hu
  have hl := mul_le_mul_of_nonneg_right hz (norm_nonneg (a-p))
  have hs := mul_le_mul_of_nonneg_left h1 (show 0 ≤ C * exp (-(31/64)*b) by positivity)
  have he := mul_le_mul_of_nonneg_left h2 (show 0 ≤ C * exp (-(31/64)*b) by positivity)
  unfold z a p at *
  rw [rate,log_exp]
  linarith [norm_nonneg (phi w₀ (exp b) t - psi w₀ t)]

theorem fixed_strip : FixedStrip := by
  intro rh
  obtain ⟨C,hC,h⟩ := unnormalized rh
  refine ⟨4*C,by positivity,?_⟩
  have hh := (rate_tendsto (by norm_num : (0:ℝ) < 31/64)).const_mul (C * width 0)
  rw [mul_zero] at hh
  filter_upwards [regular,tendsto_Y.eventually
    (hh.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/100)))] with L r ht
  have hb : 4 < log (Y L) := by linarith [r.logYlo]
  have hf := fun t => h _ t hb
  have hz : 99/100 ≤ Z w₀ (exp (log (Y L))) := by
    have hu := hf 0
    rw [V_zero,psi_zero,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hu
    change C * width 0 * exp (-(31/64)*log (Y L)) < 1/100 at ht
    linarith [(abs_le.mp hu).1]
  have he : exp (log (Y L)) = Y L := exp_log (exp_pos _)
  have ht' := fun t => normalize (t := t) hC hb hz hf
  rw [he] at hz
  simp_rw [he] at ht'
  exact ⟨hz,fun t _ => ht' t⟩

end Strip

/-- The entire analytic implication of Proposition 2, with no external
hypotheses beyond its own RH antecedent. -/
theorem proposition2 : Proposition2 :=
  LocalMass.proposition2_of_strip Strip.fixed_strip

#print axioms Strip.fixed_strip
#print axioms proposition2
end CDHDLog
