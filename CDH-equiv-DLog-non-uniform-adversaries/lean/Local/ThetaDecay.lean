import ThetaNormal

/-! Quadratic decay in the mode gives normal convergence, including the half shift. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

open Metric
variable {p : ℕ} [Fact p.Prime] {a b : ℤ} (c : CMRoots p a b)

theorem tau_im (r : R2) : (tau c r r).im =
    ((c.x:ℂ).im * ev (left c) r ^ 2 + (-(c.u:ℂ).im) * ev (right c) r ^ 2) / gap c := by
  rw [tau_def,Complex.div_ofReal_im]
  simp [Complex.mul_im]; ring

theorem ev_ne (r : R2) (hr : r ≠ 0) : ev (left c) r ≠ 0 ∨ ev (right c) r ≠ 0 := by
  by_contra! h
  have he : gap c * r.2 = 0 := by
    change (left c - right c) * r.2 = 0
    unfold ev at h; linear_combination h.1 - h.2
  have h₂ := (mul_eq_zero.mp he).resolve_left (gap_pos c).ne'
  apply hr; exact Prod.ext (by simpa [ev,h₂] using h.1) h₂

theorem tau_pos (r : R2) (hr : r ≠ 0) : 0 < (tau c r r).im := by
  rw [tau_im]
  have hx := c.upper
  have hu := neg_pos.mpr c.lower
  apply div_pos _ (gap_pos c)
  rcases ev_ne c r hr with h|h
  · exact add_pos_of_pos_of_nonneg (mul_pos hx (sq_pos_of_ne_zero h)) (by positivity)
  · exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos hu (sq_pos_of_ne_zero h))

theorem tau_cont : Continuous (fun r => tau c r r) := by
  simp_rw [tau_def]; unfold ev; fun_prop

theorem lin_cont : Continuous (fun x : R2 × Plane => lin c x.1 x.2) := by
  unfold lin ev; fun_prop

theorem tau_hom (r : R2) (t : ℝ) :
    (tau c (t • r) (t • r)).im = t^2 * (tau c r r).im := by
  rw [tau_im,tau_im]
  simp [ev]; ring

theorem lin_hom (r : R2) (t : ℝ) (z : Plane) :
    (lin c (t • r) z).im = t * (lin c r z).im := by simp [Complex.mul_im]

theorem decay (R : ℝ) :
    ∃ B : ℝ, ∀ r : R2, ∀ z : Plane, ‖z‖ ≤ R →
      -π * ((tau c r r).im + 2*(lin c r z).im) ≤ B - 2*‖r‖ := by
  let S := sphere (0:R2) 1 ×ˢ closedBall (0:Plane) R
  let h (x : R2 × Plane) :=
    (2-2*π*(lin c x.1 x.2).im)^2 / (4*(π * (tau c x.1 x.1).im))
  have ne (x : R2 × Plane) (hx : x ∈ S) : x.1 ≠ 0 := by
    have hu : ‖x.1‖ = 1 := by simpa [mem_sphere] using hx.1
    exact norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have hc : ContinuousOn h S := by
    unfold h
    apply ContinuousOn.div
    · have hl := lin_cont c
      fun_prop
    · apply Continuous.continuousOn
      simp_rw [tau_def]; unfold ev; fun_prop
    · intro x hx; have hp := tau_pos c x.1 (ne x hx); positivity
  obtain ⟨B,hB⟩ := ((isCompact_sphere _ _).prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn hc
  refine ⟨|B|,fun r z hz => ?_⟩
  by_cases hr : r = 0
  · simp [hr]
  let u := ‖r‖⁻¹ • r
  have hu : ‖u‖ = 1 := by
    simp [u,norm_smul,norm_ne_zero_iff.mpr hr]
  have hr' : ‖r‖ • u = r := smul_inv_smul₀ (norm_ne_zero_iff.mpr hr) r
  have hs : (u,z) ∈ S := ⟨by simpa [mem_sphere] using hu,by simpa [mem_closedBall] using hz⟩
  have hp := tau_pos c u (ne (u,z) hs)
  have he : -(π * (tau c u u).im * ‖r‖^2) + (2 - 2*π*(lin c u z).im)*‖r‖ ≤ |B| :=
    (quad_bound _ _ (mul_pos Real.pi_pos hp)).trans
      ((le_abs_self (h (u,z))).trans ((hB (u,z) hs).trans (le_abs_self B)))
  have ht := tau_hom c u ‖r‖
  have hl := lin_hom c u ‖r‖ z
  rw [hr'] at ht hl
  rw [ht,hl]; linarith

#print axioms decay
end CDHDLog.HyperII.Series
