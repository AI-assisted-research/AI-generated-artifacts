import KernelBounds

/-! Section 3.2, pointwise lower envelope for the integrand in (3).
The central box contributes a fixed positive mass after rescaling. -/
noncomputable section
namespace CDHDLog.LocalMass
open Filter MeasureTheory Real
open scoped Topology

def radius (L : ℝ) := delta L / (16 * π * √(k L:ℝ))
def tail (L : ℝ) := 16 * π * exp (-3 * L / 4)

theorem delta_pos (L : ℝ) : 0 < delta L := by unfold delta; positivity
theorem tail_pos (L : ℝ) : 0 < tail L := by unfold tail; positivity

theorem delta_small : Tendsto delta atTop (𝓝 0) := by
  have ht := (tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (by norm_num : -(1:ℝ)/4 < 0))).div_const 4
  have he : delta = fun x : ℝ => exp ((-1/4) * x) / 4 := by
    funext x
    unfold delta
    rw [show -x/4 = -1/4 * x by ring]
  rw [he]
  simpa [Function.comp_def] using ht

theorem central_box :
    ∀ᶠ L in atTop, Approx L → ∀ u : ℝ, |u| ≤ radius L →
      1/8 ≤ (F w₀ L (ν L u)).re * κ u := by
  have hk := κ_cont.continuousAt (x := 0)
  rw [ContinuousAt,κ_zero] at hk
  obtain ⟨ε,hε,hκ⟩ := Metric.eventually_nhds_iff.mp
    (hk.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)))
  filter_upwards [regular,delta_small.eventually (gt_mem_nhds hε),
    (rate_tendsto (by norm_num : (0:ℝ) < 3/4)).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8))] with L r hδ hsmall
  intro h u hu
  have hk' : 1 ≤ √(k L:ℝ) := by
    simpa using sqrt_le_sqrt (show (1:ℝ) ≤ k L by linarith [r.lower,r.large])
  have hd := delta_pos L
  have hb : |u| < ε := by
    apply lt_of_le_of_lt hu
    apply lt_of_le_of_lt _ hδ
    exact div_le_self hd.le (by nlinarith [pi_gt_three])
  have hc : 1/2 ≤ κ u := (show 1/2 < κ u from hκ (by simpa [Real.dist_eq] using hb)).le
  have ht : |ν L u| ≤ 1 / (4 * √(k L:ℝ)) := by
    rw [ν_abs]
    unfold radius at hu
    have hh : 0 < √(k L:ℝ) := by linarith
    field_simp at hu ⊢
    linarith
  change rate L (3/4) < 1/8 at hsmall
  have hm : 1/4 ≤ (F w₀ L (ν L u)).re := by
    linarith [central r h ht,rate_le r (by norm_num : (3:ℝ)/4 ≤ 31/16)]
  nlinarith

theorem small_box {L u B : ℝ} (h : |ν L u| ≤ B) : box (delta L * B) u = 1 := by
  rw [ν_abs,div_le_iff₀ (delta_pos _)] at h
  apply box_in
  nlinarith [abs_nonneg u,pi_gt_three]

theorem tail_large {L u : ℝ} (h : exp L ≤ |ν L u|) : 1 ≤ tail L * |u| := by
  rw [ν_abs,le_div_iff₀ (delta_pos _)] at h
  unfold delta at h
  have he : exp (3*L/4) ≤ 16 * π * |u| := by
    rw [show 3*L/4 = L + -L/4 by ring,exp_add]
    linarith
  unfold tail
  rw [show -3*L/4 = -(3*L/4) by ring,exp_neg]
  field_simp
  linarith

theorem envelope :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ L in atTop, Approx L → ∀ u : ℝ,
      (1/8) * box (radius L) u -
      3 * rate L (3/4) * box (delta L * B) u -
      2 * rate L (31/16) * box (delta L * L) u -
      majorant L (ν L u) * κ u - tail L * (|u| * κ u) ≤
      (F w₀ L (ν L u)).re * κ u := by
  obtain ⟨B,hB,h⟩ := low
  refine ⟨B,hB,?_⟩
  filter_upwards [h,high,central_box] with L hl hh hc
  intro a u
  have hb := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 3 by norm_num) (rate_pos L (3/4)).le)
    (box_nonneg (delta L*B) u)
  have he := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (rate_pos L (31/16)).le)
    (box_nonneg (delta L*L) u)
  have hm := mul_nonneg (majorant_nonneg L (ν L u)) (κ_nonneg u)
  have ht := mul_nonneg (tail_pos L).le (mul_nonneg (abs_nonneg u) (κ_nonneg u))
  rcases le_or_gt |u| (radius L) with hu|hu
  · rw [box_in hu]
    linarith [hc a u hu]
  rw [box_out hu]
  obtain ⟨h1,h2,h3⟩ := hl a
  rcases le_or_gt |ν L u| B with hB'|hB'
  · rw [small_box hB']
    linarith [mul_le_mul_of_nonneg_right (h1 _ hB') (κ_nonneg u),
      mul_le_of_le_one_right (rate_pos L (3/4)).le (κ_le u)]
  rcases le_or_gt |ν L u| L with hL|hL
  · rw [small_box hL]
    linarith [mul_le_mul_of_nonneg_right (h2 _ hB'.le hL) (κ_nonneg u),
      mul_le_of_le_one_right (rate_pos L (31/16)).le (κ_le u)]
  have hre := (abs_le.mp (Complex.abs_re_le_norm (F w₀ L (ν L u)))).1
  rcases le_or_gt |ν L u| (exp L) with hX|hX
  · have hh' := hh a _ (h3 _ hL.le hX)
    linarith [mul_le_mul_of_nonneg_right hre (κ_nonneg u),
      mul_le_mul_of_nonneg_right hh' (κ_nonneg u)]
  · have hh' := (norm_F density a.pos (ν L u)).trans (tail_large hX.le)
    linarith [mul_le_mul_of_nonneg_right hre (κ_nonneg u),
      mul_le_mul_of_nonneg_right hh' (κ_nonneg u)]

#print axioms envelope
end CDHDLog.LocalMass
