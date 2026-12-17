import Mangoldt

/-! Section 3.1. Remove prime powers using the Chebyshev ψ−θ bound. -/
noncomputable section
namespace CDHDLog.Strip
open Filter MeasureTheory Finset Real LocalMass
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_apply_prime)

def V (b t : ℝ) (n : ℕ) := (weight w₀ (exp b) n : ℂ) * phase t (offset (exp b) n)

def supportRange (b : ℝ) := Ioc 0 ⌊exp (b+4)⌋₊

theorem support_mem {b : ℝ} {n : ℕ} (hn : 0 < n) (hs : base (log n - b) ≠ 0) :
    n ∈ supportRange b ∧ exp (b-4) ≤ n := by
  have hh := abs_le.mp (base_test.bound hs)
  have he := exp_log (Nat.cast_pos.mpr hn : (0:ℝ) < n)
  refine ⟨mem_Ioc.mpr ⟨hn,Nat.le_floor ?_⟩,?_⟩
  · rw [← he,exp_le_exp]
    linarith
  · rw [← he,exp_le_exp]
    linarith

theorem V_eq (b t : ℝ) (n : ℕ) :
    V b t n = if n.Prime then smooth b t n else 0 := by
  by_cases hn : n.Prime
  · rw [V,weight,ite_eq_left hn,ite_eq_left hn,smooth,lam,vonMangoldt_apply_prime hn,
      raw,base,offset,log_div (Nat.cast_ne_zero.mpr hn.ne_zero) (exp_pos _).ne',log_exp]
    push_cast
    ring
  · simp [V,weight,hn]

theorem smooth_out {b : ℝ} (t : ℝ) {n : ℕ} (hn : n ∉ supportRange b) :
    smooth b t n = 0 := by
  by_cases h : n = 0
  · simp [h,smooth]
  have hs : base (log n - b) = 0 := by
    by_contra ht
    exact hn (support_mem (Nat.pos_of_ne_zero h) ht).1
  rw [smooth,raw,hs,zero_mul,mul_zero]

theorem V_out {b : ℝ} (t : ℝ) {n : ℕ} (hn : n ∉ supportRange b) :
    V b t n = 0 := by simp [V_eq,smooth_out t hn]

theorem smooth_bound (b t : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖smooth b t n‖ ≤ vonMangoldt n / exp (b-4) := by
  have hh : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
  rw [smooth,raw,norm_mul,norm_mul,norm_phase,mul_one,lam,norm_div,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hh,Complex.norm_natCast]
  by_cases h : base (log n-b) = 0
  · rw [h,norm_zero,mul_zero]; positivity
  have hb : ‖base (log n-b)‖ ≤ 1 := by
    rw [base,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (density.nonneg _)]
    linarith [density.bound (log n-b)]
  exact (mul_le_of_le_one_right (by positivity) hb).trans
    (div_le_div_of_nonneg_left hh (exp_pos _) (support_mem hn h).2)

theorem powers_bound (b t : ℝ) :
    ‖(∑' n, smooth b t n) - ∑' n, V b t n‖ ≤
      (Chebyshev.psi (exp (b+4)) - Chebyshev.theta (exp (b+4))) / exp (b-4) := by
  rw [tsum_eq_sum (s := supportRange b) (fun n hn => smooth_out t hn),
    tsum_eq_sum (s := supportRange b) (fun n hn => V_out t hn),← sum_sub_distrib,
    Chebyshev.psi_sub_theta_eq_sum_not_prime,sum_filter,sum_div]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro n hn
  rw [V_eq]
  by_cases hp : n.Prime
  · simp [hp]
  · simpa [hp] using smooth_bound b t (mem_Ioc.mp hn).1

theorem prime_powers :
    ∃ C : ℝ, 0 < C ∧ ∀ b t : ℝ, 0 ≤ b →
      ‖(∑' n, smooth b t n) - ∑' n, V b t n‖ ≤ C * exp (-(31/64) * b) := by
  obtain ⟨D,hD⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨(|D|+1)*exp 6,by positivity,?_⟩
  intro b t hb
  apply (powers_bound b t).trans
  apply (div_le_div_of_nonneg_right (hD _) (exp_pos _).le).trans
  rw [sqrt_eq_rpow,rpow_def_of_pos (exp_pos _),log_exp,mul_div_assoc,← exp_sub,
    mul_assoc (|D|+1),← exp_add]
  exact mul_le_mul (by linarith [le_abs_self D]) (exp_le_exp.mpr (by linarith))
    (exp_pos _).le (by positivity)

theorem unnormalized (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ b t : ℝ, 4 < b →
      ‖(∑' n, V b t n) - psi w₀ t‖ ≤ C * width t * exp (-(31/64) * b) := by
  obtain ⟨D,hD,hd⟩ := shifted rh
  obtain ⟨B,hB,hb⟩ := prime_powers
  refine ⟨D+B,by positivity,?_⟩
  intro b t h
  have hp : 0 ≤ b := by linarith
  have h1 := hd b t hp
  rw [smoothed_identity h] at h1
  rw [norm_sub_rev]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (∑' n, smooth b t n) _).trans
  have h2 := mul_le_mul_of_nonneg_right (width_one t) (show 0 ≤ B * exp (-(31/64)*b) by positivity)
  linarith [hb b t hp]

#print axioms unnormalized
end CDHDLog.Strip
