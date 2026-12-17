import ZetaGrowth

/-! A logarithmic derivative bound on a disk with a fixed margin.
The center is translated to zero. -/
noncomputable section
namespace CDHDLog.Strip
open Filter MeasureTheory Metric

theorem local_log {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : Differentiable ℂ f) (hn : ∀ z ∈ ball (0:ℂ) R, f z ≠ 0) :
    ∃ g : ℂ → ℂ, g 0 = 0 ∧ ∀ z ∈ ball (0:ℂ) R,
      HasDerivAt g (deriv f z / f z) z ∧ f z = f 0 * Complex.exp (g z) := by
  have hd : DifferentiableOn ℂ (fun z => deriv f z / f z) (ball (0:ℂ) R) :=
    hf.deriv.differentiableOn.div hf.differentiableOn hn
  obtain ⟨g,hg,hg'⟩ := hd.isExactOn_ball.with_val_at 0 0
  let u := fun z => f z * Complex.exp (-g z)
  have hu (z : ℂ) (hz : z ∈ ball (0:ℂ) R) : HasDerivAt u 0 z := by
    have hh := (hf z).hasDerivAt.mul (hg' z hz).neg.cexp
    convert hh using 1
    have h := hn z hz
    field_simp
    ring
  refine ⟨g,hg,fun z hz => ⟨hg' z hz,?_⟩⟩
  have hc : u z = u 0 := isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0:ℂ) R).isPreconnected
    (show DifferentiableOn ℂ u (ball (0:ℂ) R) from
      fun t ht => (hu t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hu t ht).deriv) hz (mem_ball_self hR)
  unfold u at hc
  rw [hg,neg_zero,Complex.exp_zero,mul_one,Complex.exp_neg,← div_eq_mul_inv,
    div_eq_iff (Complex.exp_ne_zero _)] at hc
  exact hc

theorem log_disk {f : ℂ → ℂ} {M : ℝ} (hM : 0 < M) (hf : Differentiable ℂ f)
    (hn : ∀ z ∈ ball (0:ℂ) (383/256), f z ≠ 0)
    (hu : ∀ z ∈ ball (0:ℂ) (383/256), ‖f z‖ ≤ ‖f 0‖ * Real.exp M)
    {z : ℂ} (hz : ‖z‖ ≤ 95/64) :
    ‖deriv f z / f z‖ ≤ 100000 * M := by
  have hr : (0:ℝ) < 383/256 := by norm_num
  have hs : (0:ℝ) < 1/256 := by norm_num
  obtain ⟨g,hg,hh⟩ := local_log hr hf hn
  have hd : DifferentiableOn ℂ g (ball 0 (383/256)) :=
    fun w hw => (hh w hw).1.differentiableAt.differentiableWithinAt
  have hp := norm_pos_iff.mpr (hn 0 (mem_ball_self hr))
  have hr' : Set.MapsTo g (ball 0 (383/256)) {w | w.re ≤ M} := by
    intro w hw
    have hb := hu w hw
    rw [(hh w hw).2,norm_mul,Complex.norm_exp] at hb
    exact Real.exp_le_exp.mp ((mul_le_mul_iff_right₀ hp).mp hb)
  have hsub : closedBall z (1/256) ⊆ ball (0:ℂ) (383/256) := by
    intro w hw
    rw [mem_closedBall,dist_eq_norm] at hw
    rw [mem_ball,dist_zero_right]
    linarith [norm_le_norm_sub_add w z]
  have hc : DiffContOnCl ℂ g (ball z (1/256)) :=
    (hd.mono (closure_ball_subset_closedBall.trans hsub)).diffContOnCl
  have hb (w : ℂ) (hw : w ∈ sphere z (1/256)) : ‖g w‖ ≤ 381 * M := by
    have hw' : ‖w‖ ≤ 381/256 := by
      rw [mem_sphere,dist_eq_norm] at hw
      linarith [norm_le_norm_sub_add w z]
    have hbw : w ∈ ball (0:ℂ) (383/256) := by rw [mem_ball,dist_zero_right]; linarith
    apply (Complex.borelCaratheodory_zero hM hd hr' hr hbw hg).trans
    rw [div_le_iff₀ (by linarith : 0 < 383/256-‖w‖)]
    nlinarith
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hs hc hb
  rw [(hh z (hsub (mem_closedBall_self hs.le))).1.deriv] at h
  linarith

#print axioms log_disk
end CDHDLog.Strip
