import FiniteTrials

/-! Polynomial operation counts for the online amplifier on pp. 9–10. -/
noncomputable section
namespace CDHDLog.Online

def trialPoly (x : ℕ) := 8 * x^2 * (1 + x + x)
def capPoly (x : ℕ) := 2 * (6 + trialPoly x + x)

theorem trials_le {p n : ℕ} (hp : 0 < p) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hl : ell p ≤ n) (hd : 1 / δ ≤ n) (he : Real.log (1 / η) ≤ n) :
    trials p δ η ≤ trialPoly n := by
  have hp' : (p : ℝ) ≤ (2 : ℝ)^ell p := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) p
  have hlog : Real.log (2 * p / η) ≤ 1 + (n : ℝ) + n := by
    have hu := Real.log_le_log (by positivity) hp'
    rw [Real.log_pow] at hu
    have he' : (ell p : ℝ) ≤ n := by exact_mod_cast hl
    have htwo : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    rw [Real.log_div (by positivity) hη.ne', Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_div one_ne_zero hη.ne', Real.log_one] at he
    nlinarith
  unfold trials
  rw [Nat.ceil_le]
  unfold trialPoly
  push_cast
  refine (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 8 * (δ ^ 2)⁻¹)).trans ?_
  rw [← inv_pow]
  rw [one_div] at hd
  gcongr

theorem attempts_le {t n : ℕ} {η : ℝ} (hη : 0 < η)
    (ht : t ≤ trialPoly n) (he : Real.log (1 / η) ≤ n) :
    attempts t η ≤ capPoly n := by
  by_cases h : t = 0
  · simp [attempts, h]
  have hl : Real.log (6 * t / η) ≤ 6 + (trialPoly n : ℝ) + n := by
    rw [Real.log_div (by positivity) hη.ne', Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_div one_ne_zero hη.ne', Real.log_one] at he
    have ht' : (t : ℝ) ≤ trialPoly n := by exact_mod_cast ht
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6),
      Real.log_le_sub_one_of_pos (by positivity : 0 < (t:ℝ))]
  unfold attempts
  rw [Nat.ceil_le, div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  unfold capPoly
  push_cast
  have hlog := mul_le_mul_of_nonneg_left
    (show (1:ℝ) ≤ 2 * Real.log 2 by linarith [Real.log_two_gt_d9])
    (show 0 ≤ 6 + (trialPoly n : ℝ) + n by positivity)
  exact hl.trans (by linarith)

open Polynomial in
theorem budget : Budget := by
  let T : Polynomial ℕ := 8 * X^2 * (1 + X + X)
  let R : Polynomial ℕ := 2 * (6 + T + X)
  refine ⟨2 * X + 1 + (T + 3 * T * R * X + T^2), ?_⟩
  intro p hp δ η hδ _ hη _
  let n := ell p + ⌈1 / δ⌉₊ + ⌈Real.log (1 / η)⌉₊
  have hl : ell p ≤ n := by unfold n; omega
  have hd : 1 / δ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast
    (show ⌈1 / δ⌉₊ ≤ n by unfold n; omega))
  have he : Real.log (1 / η) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast
    (show ⌈Real.log (1 / η)⌉₊ ≤ n by unfold n; omega))
  have ht := trials_le hp.out.pos hδ hη hl hd he
  have hr := attempts_le hη ht he
  have evT : T.eval n = trialPoly n := by simp [T, trialPoly]
  have evR : R.eval n = capPoly n := by simp [R, capPoly, evT]
  change work p δ η ≤ eval n _
  simp only [eval_add, eval_mul, eval_ofNat, eval_X, eval_one, eval_pow, evT, evR]
  unfold work
  dsimp only
  split
  · rename_i h
    apply le_trans _ (Nat.le_add_right _ _)
    have h' : (p : ℝ) ≤ 2 * n + 1 := by linarith [show 2 / δ = 2 * (1 / δ) by ring]
    exact_mod_cast h'
  · apply le_trans _ (Nat.le_add_left _ _)
    gcongr

theorem lemma9 : Lemma9 := ⟨accuracy, budget⟩

#print axioms lemma9
end CDHDLog.Online
