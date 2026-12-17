import Windows

/-! Complete the Fourier part of Proposition 2, conditional on explicit
single-prime estimates. -/
noncomputable section
namespace CDHDLog.LocalMass
open Filter MeasureTheory Real

def firstMoment := ∫ u, |u| * κ u

theorem firstMoment_nonneg : 0 ≤ firstMoment :=
  integral_nonneg (fun u => mul_nonneg (abs_nonneg _) (κ_nonneg u))

theorem integrated :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ L in atTop, Approx L →
      radius L / 4 -
      6 * rate L (3/4) * delta L * B -
      4 * rate L (31/16) * delta L * L -
      8 * delta L * rate L 2 - tail L * firstMoment ≤
      (∫ u, F w₀ L (ν L u) * (κ u:ℂ)).re := by
  obtain ⟨B,hB,h⟩ := envelope
  refine ⟨B,hB,?_⟩
  filter_upwards [h,regular,rate_absorb 16 (by norm_num : (23:ℝ)/8 < 47/16)]
    with L he r h16
  intro a
  have h1 := (box_int (radius L)).const_mul (1/8:ℝ)
  have h2 := (box_int (delta L*B)).const_mul (3 * rate L (3/4))
  have h3 := (box_int (delta L*L)).const_mul (2 * rate L (31/16))
  have h4 := majorant_int a
  have h5 := κ_moment.const_mul (tail L)
  have hu := integral_mono ((((h1.sub h2).sub h3).sub h4).sub h5) (F_re_int a) (he a)
  have hd := delta_pos L
  have hl := r.pos
  have hb : 0 ≤ B := by linarith
  rw [integral_sub' (((h1.sub h2).sub h3).sub h4) h5,
    integral_sub' ((h1.sub h2).sub h3) h4,integral_sub' (h1.sub h2) h3,integral_sub' h1 h2,
    integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul (tail L),
    box_total (by unfold radius; positivity : 0 ≤ radius L),
    box_total (mul_nonneg hd.le hb),box_total (mul_nonneg hd.le hl.le)] at hu
  rw [F_re a]
  unfold firstMoment
  linarith [majorant_bound r a h16]

theorem tail_cost {L : ℝ} (r : Regular L) :
    tail L ≤ 64 * π * delta L * rate L (3/4) := by
  have hh : exp (-L/2) ≤ rate L (3/4) := by
    unfold rate
    exact exp_le_exp.mpr (by linarith [r.lower,r.upper,r.large])
  unfold tail delta
  rw [show -3*L/4 = -L/4 + -L/2 by ring,exp_add]
  linarith [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 16*π*exp (-L/4))]

theorem error_cost {L B : ℝ} (r : Regular L) :
    6 * rate L (3/4) * delta L * B +
    4 * rate L (31/16) * delta L * L +
    8 * delta L * rate L 2 + tail L * firstMoment ≤
      (6*B + 4 + 8 + 64 * π * firstMoment) * rate L (3/4) * delta L := by
  have hh : rate L (31/16) * L ≤ rate L (3/4) := by
    nth_rw 2 [rate_L r.pos]
    rw [rate_mul]
    exact rate_le r (by norm_num)
  linarith [mul_le_mul_of_nonneg_right hh (delta_pos L).le,
    mul_le_mul_of_nonneg_right (rate_le r (by norm_num : (3:ℝ)/4 ≤ 2)) (delta_pos L).le,
    mul_le_mul_of_nonneg_right (tail_cost r) firstMoment_nonneg]

theorem core_cost (D : ℝ) :
    ∀ᶠ L in atTop, D * rate L (3/4) * delta L ≤ radius L / 8 := by
  filter_upwards [regular,rate_absorb (128 * π * D) (by norm_num : (1:ℝ)/2 < 3/4)]
    with L r h
  have hh : rate L (1/2) ≤ (√(k L:ℝ))⁻¹ := by
    rw [← show √(rate L 1) = rate L (1/2) from rate_sqrt _ _,
      show rate L 1 = L⁻¹ by simp [rate,exp_neg,exp_log r.pos],sqrt_inv]
    simpa only [one_div] using one_div_le_one_div_of_le (sqrt_pos.mpr r.kpos) (sqrt_le_sqrt r.upper)
  have hk := sqrt_pos.mpr r.kpos
  have ht := h.trans hh
  rw [← one_div,le_div_iff₀ hk] at ht
  have hd := delta_pos L
  unfold radius
  field_simp
  linarith [mul_le_mul_of_nonneg_right ht hd.le]

theorem retained :
    ∀ᶠ L in atTop, Approx L → Retained w₀ (1 / (128 * π)) L := by
  obtain ⟨B,hB,h⟩ := integrated
  filter_upwards [regular,h,core_cost (6*B+4+8+64*π*firstMoment)] with L r he hc
  intro a
  apply retained_of_κ density a.pos
  have hh := (error_cost (B := B) r).trans hc
  rw [show 1 / (128 * π) * delta L / √(k L:ℝ) = radius L / 8 by unfold radius; ring]
  linarith [he a]

/-- It is enough to bound the single-prime distribution for the one
fixed bump and the frequencies in `Approx`. -/
def PrimeEstimate : Prop := RiemannHypothesis → ∀ᶠ L in atTop, Approx L

theorem local_of_prime (h : PrimeEstimate) : LocalEstimate := by
  intro rh
  refine ⟨w₀,density,1/(128*π),by positivity,?_⟩
  filter_upwards [h rh,retained] with L hp hr
  exact ⟨hp.Zlo,hr hp⟩

theorem proposition2_of_prime (h : PrimeEstimate) : Proposition2 :=
  proposition2_of_local (local_of_prime h)

#print axioms retained
#print axioms proposition2_of_prime
end CDHDLog.LocalMass
