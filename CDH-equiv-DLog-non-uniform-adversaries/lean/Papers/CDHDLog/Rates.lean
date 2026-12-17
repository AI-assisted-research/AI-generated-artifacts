import Frequencies
import Psi

/-! Explicit powers of L for the low and high frequency estimates.
The margin allows use of a weaker zeta estimate than Lemma 3. -/
noncomputable section
namespace CDHDLog.LocalMass
open Filter Real

def rate (L c : ℝ) := exp (-c * log L)

theorem rate_pos (L c : ℝ) : 0 < rate L c := exp_pos _

theorem rate_mul (L c d : ℝ) : rate L c * rate L d = rate L (c+d) := by
  unfold rate
  rw [← exp_add]
  congr 1
  ring

theorem rate_pow (L c : ℝ) (n : ℕ) : rate L c ^ n = rate L (c*n) := by
  unfold rate
  rw [← exp_nat_mul]
  congr 1
  ring

theorem rate_sqrt (L c : ℝ) : √(rate L c) = rate L (c/2) := by
  rw [sqrt_eq_rpow,rpow_def_of_pos (rate_pos _ _)]
  unfold rate
  rw [log_exp]
  congr 1
  ring

theorem rate_L {L : ℝ} (h : 0 < L) : L = rate L (-1) := by
  simp [rate,exp_log h]

theorem rate_zero (L : ℝ) : rate L 0 = 1 := by simp [rate]

theorem rate_tendsto {c : ℝ} (hc : 0 < c) : Tendsto (fun L => rate L c) atTop (nhds 0) := by
  exact tendsto_exp_atBot.comp (tendsto_log_atTop.const_mul_atTop_of_neg (neg_neg_of_pos hc))

theorem rate_le {L c d : ℝ} (r : Regular L) (h : d ≤ c) : rate L c ≤ rate L d := by
  unfold rate
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (by linarith [r.large]))

theorem rate_absorb (C : ℝ) {c d : ℝ} (h : d < c) :
    ∀ᶠ L in atTop, C * rate L c ≤ rate L d := by
  have ht := (rate_tendsto (sub_pos.mpr h)).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with L hl
  change C * rate L (c-d) < 1 at hl
  simpa only [mul_assoc,rate_mul,sub_add_cancel,one_mul] using
    mul_le_mul_of_nonneg_right hl.le (rate_pos L d).le

theorem k_large (C : ℝ) : ∀ᶠ L in atTop, C * log L ≤ (k L : ℝ) := by
  filter_upwards [regular,
    (isLittleO_pow_log_id_atTop (n := 2)).bound (show 0 < 1 / (4 * (|C| + 1)) by positivity)]
    with L r h
  simp only [Real.norm_eq_abs,id_eq,abs_of_pos r.pos,abs_of_nonneg (sq_nonneg (log L))] at h
  field_simp at h
  apply (mul_le_mul_iff_left₀ (show 0 < log L by linarith [r.large])).mp
  nlinarith [mul_le_mul_of_nonneg_left r.logYhi r.kpos.le,r.exact,
    mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg (log L))]

theorem geometric_small {ρ : ℝ} (hp : 0 < ρ) (hr : ρ < 1) :
    ∀ᶠ L in atTop, ρ^(k L) ≤ rate L 2 := by
  filter_upwards [k_large (2 / (-log ρ))] with L h
  rw [← exp_log hp,← exp_nat_mul,rate,exp_le_exp]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith [log_neg hp hr] : 0 < -log ρ)] at h
  linarith

structure Approx (L : ℝ) : Prop where
  Zlo : 99/100 ≤ Z w₀ (Y L)
  atom : ∀ q ∈ primes L, a w₀ L q ≤ rate L (63/16)
  compact : ∀ t : ℝ, |t| ≤ log L → ‖phi w₀ (Y L) t - psi w₀ t‖ ≤ rate L (7/4)
  large : ∀ t : ℝ, |t| ≤ exp L → ‖phi w₀ (Y L) t - psi w₀ t‖ ≤ rate L (7/8) / 4

theorem Approx.pos {L : ℝ} (h : Approx L) : 0 < Z w₀ (Y L) := by linarith [h.Zlo]

theorem Approx.norm_phi {L : ℝ} (h : Approx L) (t : ℝ) : ‖phi w₀ (Y L) t‖ ≤ 1 := by
  rw [← sum_z density]
  apply (norm_sum_le _ _).trans
  simp [norm_z density h.pos, sum_a density h.pos]

theorem Approx.collision {L : ℝ} (h : Approx L) (r : Regular L) (t : ℝ) :
    ‖phi w₀ (Y L) t ^ k L - F w₀ L t‖ ≤ rate L (31/16) := by
  apply (LocalMass.collision density h.pos t (rate_pos _ _).le h.atom).trans
  have hb : (k L : ℝ) * ((k L:ℝ)-1) ≤ L*L := by
    nlinarith [r.upper,r.kpos]
  calc
    _ ≤ L*L * rate L (63/16) := by
      nlinarith [mul_le_mul_of_nonneg_right hb (rate_pos L (63/16)).le,
        show 0 ≤ L*L * rate L (63/16) from mul_nonneg (mul_self_nonneg L) (rate_pos _ _).le]
    _ = _ := by
      nth_rw 1 2 [rate_L r.pos]
      rw [rate_mul,rate_mul]
      norm_num

#print axioms Approx.collision
end CDHDLog.LocalMass
