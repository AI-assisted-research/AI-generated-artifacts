import Low
import Moment

/-! Section 3.2, high frequencies. Reserve 2⌊k/8⌋ factors for the
diagonal moment. -/
noncomputable section
namespace CDHDLog.LocalMass
open Filter Real

def order (L : ℝ) := k L / 8

theorem order_le (L : ℝ) : 8 * order L ≤ k L := by unfold order; omega

def majorant (L t : ℝ) := rate L (7/8) ^ (k L - 2*order L) *
    ((2 * ‖phi w₀ (Y L) t‖) ^ (2*order L) + rate L (23/8)^order L)

theorem majorant_nonneg (L t : ℝ) : 0 ≤ majorant L t := by
  unfold majorant
  have := rate_pos L (7/8)
  have := rate_pos L (23/8)
  positivity

variable {L t : ℝ}

theorem kA (r : Regular L) : k L * rate L (63/16) ≤ rate L (47/16) := by
  apply (mul_le_mul_of_nonneg_right r.upper (rate_pos L (63/16)).le).trans
  nth_rw 1 [rate_L r.pos]
  rw [rate_mul]
  norm_num

theorem high :
    ∀ᶠ L in atTop, Approx L → ∀ t : ℝ, ‖phi w₀ (Y L) t‖ ≤ rate L (7/8) / 2 →
      ‖F w₀ L t‖ ≤ majorant L t := by
  filter_upwards [regular,rate_absorb 16 (by norm_num : (23:ℝ)/8 < 47/16),
    rate_absorb 4 (by norm_num : (7:ℝ)/8 < 47/16/2)] with L r h16 h4
  intro h t ht
  have hp := rate_pos L (7/8)
  have hm := rate_pos L (47/16)
  have hη := rate_pos L (23/8)
  have hka : 0 ≤ (k L:ℝ) * rate L (63/16) := mul_nonneg r.kpos.le (rate_pos _ _).le
  have hb : (k L:ℝ) * rate L (63/16) + √(k L * rate L (63/16)) ≤ 2 * √(rate L (47/16)) := by
    have hu := sqrt_le_sqrt (kA r)
    rw [rate_sqrt] at hu ⊢
    linarith [kA r,rate_le r (by norm_num : (47:ℝ)/16/2 ≤ 47/16)]
  have hs : 4 * √(rate L (47/16)) ≤ rate L (7/8) := by rwa [rate_sqrt]
  let b := ‖phi w₀ (Y L) t‖
  let c := 2 * √(rate L (47/16))
  have hbc : b+c ≤ rate L (7/8) := by unfold b c; linarith
  have hb0 : 0 ≤ b := norm_nonneg _
  have hc0 : 0 ≤ c := by unfold c; positivity
  apply (decay density h.pos t (rate_pos _ _).le h.atom).trans
  calc
    _ ≤ (b+c)^k L := by
      apply pow_le_pow_left₀ (by positivity)
      unfold b c
      linarith
    _ = (b+c)^(k L-2*order L) * (b+c)^(2*order L) := by
      rw [← pow_add,Nat.sub_add_cancel (by have := order_le L; omega)]
    _ ≤ _ := by
      unfold majorant
      apply mul_le_mul (pow_le_pow_left₀ (by positivity) hbc _) _ (by positivity) (by positivity)
      rcases le_total c b with hcb | hcb
      · exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (by positivity)
          (show b+c ≤ 2*b by linarith) _) (by positivity)
      · apply le_add_of_nonneg_of_le (by positivity)
        rw [pow_mul]
        apply pow_le_pow_left₀ (by positivity)
        have hc : (2*c)^2 ≤ rate L (23/8) := by
          unfold c
          nlinarith [sq_sqrt hm.le]
        exact (pow_le_pow_left₀ (by positivity) (by linarith : b+c ≤ 2*c) _).trans hc

theorem saved (r : Regular L) :
    rate L (7/8)^(k L - 2*order L) * rate L (23/8)^order L ≤
      exp (-L/4) * rate L 2 := by
  have hr := order_le L
  have hk : (k L:ℝ) ≤ 8 * (order L:ℝ) + 8 := by
    exact_mod_cast (show k L ≤ 8 * order L + 8 by unfold order; omega)
  rw [rate_pow,rate_pow,rate_mul]
  rw [Nat.cast_sub (by omega : 2*order L ≤ k L)]
  push_cast
  unfold rate
  rw [← exp_add,exp_le_exp]
  have hl := r.large
  have hu : L ≤ 4 * k L * log L := by
    nlinarith [mul_le_mul_of_nonneg_left r.logYhi r.kpos.le,r.exact]
  have hb : (k L:ℝ) + 2 ≤ 7/8 * ((k L:ℝ)-2*order L) + 23/8 * order L := by
    linarith [r.lower]
  nlinarith [mul_le_mul_of_nonneg_right hb (show 0 ≤ log L by linarith)]

theorem moment_cost (r : Regular L) (h16 : 16 * rate L (47/16) ≤ rate L (23/8)) :
    2 ^ (2 * order L) * ((order L).factorial * rate L (63/16)^order L) ≤
      rate L (23/8)^order L := by
  have ho : (order L : ℝ) ≤ (k L:ℝ) := by
    exact_mod_cast (show order L ≤ k L by have := order_le L; omega)
  have hh : ((order L).factorial : ℝ) ≤ (k L : ℝ)^order L :=
    (factorial_bound _).trans (pow_le_pow_left₀ (by positivity) (by linarith [r.lower,r.large]) _)
  have hp := rate_pos L (63/16)
  rw [pow_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (pow_nonneg hp.le _))
    (by positivity : 0 ≤ ((2:ℝ)^2)^order L)).trans
  rw [← mul_pow,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  linarith [kA r,rate_pos L (47/16)]

#print axioms high
#print axioms saved
#print axioms moment_cost
end CDHDLog.LocalMass
