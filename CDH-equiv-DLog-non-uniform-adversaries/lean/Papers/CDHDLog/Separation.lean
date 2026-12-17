import Tuples

/-! Distinct products of at most k/8 sampled primes have log spacing ≥ Δ. -/
noncomputable section
namespace CDHDLog.LocalMass
open Finset Real
variable {L : ℝ} {r : ℕ} {l t : List ℕ}

theorem log_upper (hl : l ∈ draws L r) :
    log l.prod ≤ r * (log (Y L) + 4) := by
  obtain ⟨rfl,hh⟩ := mem_draws.mp hl
  clear hl
  induction l with
  | nil => simp
  | cons q l ih =>
    have hq := mem_primes.mp (hh q (by simp))
    have hl : l ∈ draws L l.length := mem_draws.mpr ⟨rfl,fun u hu => hh u (by simp [hu])⟩
    rw [List.prod_cons,Nat.cast_mul,log_mul (Nat.cast_ne_zero.mpr hq.1.ne_zero)
      (Nat.cast_ne_zero.mpr (draws_pos hl).ne'), List.length_cons]
    rw [Nat.cast_add,Nat.cast_one]
    linarith [hq.logbounds.2,ih (mem_draws.mp hl).2]

theorem prod_bound (h : Regular L) (hr : 8*r ≤ k L) (hl : l ∈ draws L r) :
    (l.prod:ℝ) ≤ exp (L / 4) := by
  rw [← log_le_log_iff (Nat.cast_pos.mpr (draws_pos hl)) (exp_pos _),log_exp]
  have hr' : 8*(r:ℝ) ≤ k L := by exact_mod_cast hr
  have hh := h.logYlo
  nlinarith [log_upper hl,h.exact,mul_le_mul_of_nonneg_right hr'
    (show 0 ≤ log (Y L) by linarith),mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) r)]

theorem log_gap (h : Regular L) (hr : 8*r ≤ k L) (hl : l ∈ draws L r) (ht : t ∈ draws L r)
    (hlt : l.prod < t.prod) : delta L ≤ log t.prod - log l.prod := by
  have hpt : 0 < (t.prod:ℝ) := Nat.cast_pos.mpr (draws_pos ht)
  have hpl : 0 < (l.prod:ℝ) := Nat.cast_pos.mpr (draws_pos hl)
  have hlt' : (l.prod:ℝ) + 1 ≤ t.prod := by exact_mod_cast hlt
  have hb := log_le_sub_one_of_pos (div_pos hpl hpt)
  rw [log_div hpl.ne' hpt.ne'] at hb
  calc
    delta L ≤ 1 / exp (L/4) := by
      unfold delta
      rw [neg_div,exp_neg,one_div]
      linarith [show 0 < (exp (L/4))⁻¹ by positivity]
    _ ≤ 1 / t.prod := one_div_le_one_div_of_le hpt (prod_bound h hr ht)
    _ ≤ 1 - (l.prod:ℝ) / t.prod := by
      rw [le_sub_iff_add_le,← add_div,div_le_iff₀ hpt]
      linarith
    _ ≤ _ := by linarith

theorem separation (h : Regular L) (hr : 8*r ≤ k L) (hl : l ∈ draws L r) (ht : t ∈ draws L r)
    (hne : l.prod ≠ t.prod) : delta L ≤ |shift L r l - shift L r t| := by
  unfold shift
  rcases lt_or_gt_of_ne hne with hh | hh
  · exact le_abs.mpr (Or.inr (by linarith [log_gap h hr hl ht hh]))
  · exact le_abs.mpr (Or.inl (by linarith [log_gap h hr ht hl hh]))

#print axioms separation
end CDHDLog.LocalMass
