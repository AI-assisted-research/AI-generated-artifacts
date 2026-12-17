import LogDisk

/-! Under RH the logarithmic derivative of the pole-removed zeta
function is O(log(2+|Im s|)) on the fixed strip 33/64 ≤ Re s ≤ 2. -/
noncomputable section
namespace CDHDLog.Strip
open Filter MeasureTheory Metric

theorem lower_center :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ s : ℂ, s.re = 2 → 1 ≤ D * ‖riemannZeta₁ s‖ := by
  let μ : ℕ → ℂ := fun n => ↑(ArithmeticFunction.moebius n)
  let D := ∑' n, ‖LSeries.term μ 2 n‖
  refine ⟨max 1 D,le_max_left _ _,?_⟩
  intro s hs
  have hp : 1 < s.re := by linarith
  have hh : Summable (LSeries.term μ s) := ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hp
  have hd : ‖LSeries μ s‖ ≤ D := by
    refine (norm_tsum_le_tsum_norm hh.norm).trans ?_
    unfold D
    exact le_of_eq (tsum_congr fun n => by simp [LSeries.norm_term_eq,hs])
  have he : riemannZeta s * LSeries μ s = 1 := by
    rw [← LSeries_one_eq_riemannZeta hp]
    exact LSeries_one_mul_Lseries_moebius hp
  have hz : s ≠ 1 := by intro h; rw [h] at hs; norm_num at hs
  have hl : 1 ≤ ‖s - 1‖ := by
    have h := Complex.re_le_norm (s-1)
    rw [Complex.sub_re,Complex.one_re,hs] at h
    linarith
  have hζ : ‖riemannZeta s‖ ≤ ‖riemannZeta₁ s‖ := by
    rw [pole_removed hz,norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) hl
  have hm := mul_le_mul (hd.trans (le_max_right 1 _)) hζ (norm_nonneg _) (by positivity)
  rwa [mul_comm,← norm_mul,he,norm_one] at hm

def ordinate (t : ℝ) : ℂ := 2 + t * Complex.I

theorem ordinate_re (t : ℝ) : (ordinate t).re = 2 := by simp [ordinate]

theorem ordinate_bound (t : ℝ) : ‖ordinate t‖ ≤ 2 + |t| := by
  unfold ordinate
  exact (norm_add_le _ _).trans (by simp)

theorem disk_re {t : ℝ} {w : ℂ} (hw : w ∈ ball (0:ℂ) (383/256)) :
    1/2 < (w + ordinate t).re := by
  rw [mem_ball,dist_zero_right] at hw
  rw [Complex.add_re,ordinate_re]
  linarith [(abs_le.mp (Complex.abs_re_le_norm w)).1]

def ZD (s : ℂ) := deriv riemannZeta₁ s / riemannZeta₁ s

theorem ZD_holo (rh : RiemannHypothesis) :
    DifferentiableOn ℂ ZD {z : ℂ | 1/2 < z.re} :=
  differentiable_riemannZeta₁.deriv.differentiableOn.div
    differentiable_riemannZeta₁.differentiableOn (fun _ hz => ne_zero rh hz)

theorem vertical (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 33/64 ≤ s.re → s.re ≤ 2 →
      ‖ZD s‖ ≤ C * (1 + Real.log (2+|s.im|)) := by
  obtain ⟨D,hD,hd⟩ := lower_center
  have hD' : 0 < D := by linarith
  have hlog := Real.log_pos (by linarith : 1 < 75*D)
  refine ⟨100000 * (Real.log (75*D) + 2),by positivity,?_⟩
  intro s hs hs'
  let t := s.im
  let c := ordinate t
  let f := fun z => riemannZeta₁ (z+c)
  let M := Real.log (75 * D) + 2 * Real.log (2 + |t|)
  have ht := Real.log_pos (show 1 < 2+|t| by linarith [abs_nonneg t])
  have hm : 0 < M := by unfold M; positivity
  have hf : Differentiable ℂ f := differentiable_riemannZeta₁.comp (differentiable_id.add_const c)
  have hu (z : ℂ) (hz : z ∈ ball (0:ℂ) (383/256)) :
      ‖f z‖ ≤ ‖f 0‖ * Real.exp M := by
    have hg := vertical_growth (disk_re (t := t) hz).le
    rw [mem_ball,dist_zero_right] at hz
    have hb : 1+‖z+c‖ ≤ 5*(2+|t|) := by
      unfold c
      linarith [ordinate_bound t,norm_add_le z (ordinate t),abs_nonneg t]
    have he : Real.exp M = 75 * D * (2+|t|)^2 := by
      unfold M
      rw [Real.exp_add,Real.exp_log (by positivity),
        two_mul,Real.exp_add,Real.exp_log (by positivity),sq]
    have hc := hd c (ordinate_re t)
    unfold f
    rw [zero_add,he]
    change ‖riemannZeta₁ (z+c)‖ ≤ _
    refine hg.trans ?_
    nlinarith [pow_le_pow_left₀ (by positivity) hb 2,
      mul_le_mul_of_nonneg_right hc (sq_nonneg (2+|t|))]
  have hh : ‖s-c‖ ≤ 95/64 := by
    have he : s-c = ((s.re-2:ℝ):ℂ) := by
      unfold c ordinate t
      apply Complex.ext <;> simp
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_le]
    constructor <;> linarith
  have hb := log_disk hm hf (fun z hz => ne_zero rh (disk_re hz)) hu hh
  have hder : deriv f (s-c) = deriv riemannZeta₁ s := by
    have h := (differentiable_riemannZeta₁ (s-c+c)).hasDerivAt.comp (s-c)
      ((hasDerivAt_id' (s-c)).add_const c)
    simpa [Function.comp_def, f] using h.deriv
  rw [hder,show f (s-c) = riemannZeta₁ s by simp [f]] at hb
  refine hb.trans ?_
  unfold M t
  nlinarith

#print axioms vertical
end CDHDLog.Strip
