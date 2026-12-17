import Rates

/-! Section 3.2, low frequencies. On the central window Bernoulli's
inequality suffices for a lower bound. Keep explicit errors elsewhere. -/
noncomputable section
namespace CDHDLog.LocalMass
open Filter Real

theorem powers_lipschitz {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) :
    ‖x^n - y^n‖ ≤ n * ‖x-y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (y^n*x) _).trans ?_
    rw [← sub_mul,← mul_sub,norm_mul,norm_mul,norm_pow y]
    exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hx).trans ih)
      (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hy))

variable {L t : ℝ}

theorem compact_compare (r : Regular L) (h : Approx L) (ht : |t| ≤ log L) :
    (psi w₀ t).re ^ k L - rate L (3/4) - rate L (31/16) ≤ (F w₀ L t).re := by
  have hh : ‖phi w₀ (Y L) t^k L - psi w₀ t^k L‖ ≤ rate L (3/4) := by
    refine (powers_lipschitz (h.norm_phi _) (norm_psi t) _).trans ?_
    refine (mul_le_mul r.upper (h.compact t ht) (norm_nonneg _) r.pos.le).trans ?_
    nth_rw 1 [rate_L r.pos]
    rw [rate_mul]
    norm_num
  have hu := (Complex.re_le_norm _).trans (h.collision r t)
  rw [Complex.sub_re] at hu
  rw [norm_sub_rev] at hh
  have h' := (Complex.re_le_norm _).trans hh
  rw [Complex.sub_re,← psi_real t,← Complex.ofReal_pow,Complex.ofReal_re] at h'
  linarith

theorem central (r : Regular L) (h : Approx L) (ht : |t| ≤ 1 / (4 * √(k L:ℝ))) :
    1/2 - rate L (3/4) - rate L (31/16) ≤ (F w₀ L t).re := by
  have hk : 1 ≤ (k L:ℝ) := by linarith [r.lower,r.large]
  have hs : 1 ≤ √(k L:ℝ) := by simpa using sqrt_le_sqrt hk
  have ht' : |t| ≤ 1/4 :=
    ht.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hq : t^2 ≤ 1/16 := by nlinarith [(abs_le.mp ht').1,(abs_le.mp ht').2]
  have htk : 16 * (k L:ℝ) * t^2 ≤ 1 := by
    rw [le_div_iff₀ (by linarith : 0 < 4 * √(k L:ℝ))] at ht
    have hu := pow_le_pow_left₀ (show 0 ≤ |t| * (4 * √(k L:ℝ)) by positivity) ht 2
    rw [mul_pow,mul_pow,sq_abs,sq_sqrt (Nat.cast_nonneg _)] at hu
    linarith
  have hb : (1:ℝ)/2 ≤ (psi w₀ t).re ^ k L := by
    refine le_trans ?_ (pow_le_pow_left₀ (show 0 ≤ 1 - 8*t^2 by linarith) (psi_quadratic t) _)
    rw [sub_eq_add_neg]
    refine le_trans ?_ (one_add_mul_le_pow (by linarith) _)
    linarith
  linarith [compact_compare r h (show |t| ≤ log L by linarith [r.large])]

theorem low :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ L in atTop, Approx L →
      (∀ t : ℝ, |t| ≤ B → -3 * rate L (3/4) ≤ (F w₀ L t).re) ∧
      (∀ t : ℝ, B ≤ |t| → |t| ≤ L → -2 * rate L (31/16) ≤ (F w₀ L t).re) ∧
      (∀ t : ℝ, L ≤ |t| → |t| ≤ exp L → ‖phi w₀ (Y L) t‖ ≤ rate L (7/8) / 2) := by
  obtain ⟨C,hC,hψ⟩ := psi_decay
  let B := 4*C+1
  obtain ⟨ρ,hp,hr,hg⟩ := psi_gap B
  have hB : 1 ≤ B := by unfold B; linarith
  refine ⟨B,hB,?_⟩
  filter_upwards [regular,tendsto_log_atTop.eventually (eventually_ge_atTop B),
    geometric_small hp hr, geometric_small (by norm_num : (0:ℝ) < 1/2) (by norm_num),
    rate_absorb (4*C) (show (7:ℝ)/8 < 1 by norm_num)]
    with L r hL hρ he hC'
  intro h
  have hr' : rate L (7/8) ≤ 1 := (rate_le r (by norm_num : (0:ℝ) ≤ 7/8)).trans (rate_zero _).le
  refine ⟨?_,?_,?_⟩
  · intro t ht
    have ht' := compact_compare r h (ht.trans hL)
    have hb : -rate L 2 ≤ (psi w₀ t).re ^ k L := by
      by_cases hsg : 0 ≤ (psi w₀ t).re
      · exact le_trans (neg_nonpos.mpr (rate_pos _ _).le) (pow_nonneg hsg _)
      have hu : |(psi w₀ t).re| ≤ ρ := abs_le.mpr ⟨hg t ht,by linarith⟩
      have hh := (pow_le_pow_left₀ (abs_nonneg _) hu (k L)).trans hρ
      rw [← abs_pow] at hh
      exact (abs_le.mp hh).1
    linarith [rate_le r (by norm_num : (3:ℝ)/4 ≤ 31/16),
      rate_le r (by norm_num : (3:ℝ)/4 ≤ 2)]
  · intro t hl ht
    have hψ' : ‖psi w₀ t‖ ≤ 1/4 := by
      unfold B at hl
      nlinarith [hψ t,norm_nonneg (psi w₀ t)]
    have hb : ‖phi w₀ (Y L) t‖ ≤ 1/2 := by
      have h' := h.large t (ht.trans (by linarith [add_one_le_exp L]))
      linarith [norm_le_norm_sub_add (phi w₀ (Y L) t) (psi w₀ t)]
    have hu := (pow_le_pow_left₀ (norm_nonneg _) hb (k L)).trans he
    rw [← norm_pow] at hu
    have hv := (Complex.re_le_norm _).trans (h.collision r t)
    rw [Complex.sub_re] at hv
    linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans hu)).1,
      rate_le r (by norm_num : (31:ℝ)/16 ≤ 2)]
  · intro t hl ht
    have hψ' : ‖psi w₀ t‖ ≤ rate L (7/8) / 4 := by
      have hi : rate L 1 = L⁻¹ := by simp [rate,exp_neg,exp_log r.pos]
      rw [hi,← div_eq_mul_inv,div_le_iff₀ r.pos] at hC'
      apply (mul_le_mul_iff_right₀ r.pos).mp
      nlinarith [hψ t,mul_le_mul_of_nonneg_right hl (norm_nonneg (psi w₀ t))]
    linarith [h.large t ht,norm_le_norm_sub_add (phi w₀ (Y L) t) (psi w₀ t)]

#print axioms low
#print axioms central
end CDHDLog.LocalMass
