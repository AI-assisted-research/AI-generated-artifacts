import Integrated

/-! Proposition 2 from Lemma 3 or a weaker fixed-strip estimate.
The latter requires frequencies only up to X. -/
noncomputable section
namespace CDHDLog.LocalMass
open Filter Real

theorem log_absorb (C : ℝ) {c d : ℝ} (h : d < c) :
    ∀ᶠ L in atTop, C * (log L)^2 * rate L c ≤ rate L d := by
  have hh : 0 < c-d := by linarith
  have ht := tendsto_exp_atTop.comp (tendsto_log_atTop.const_mul_atTop hh)
  filter_upwards [ht.eventually ((isLittleO_pow_log_id_atTop (n := 2)).bound
    (show 0 < (c-d)^2 / (|C|+1) by positivity))] with L hl
  change ‖log (exp ((c-d) * log L)) ^ 2‖ ≤ (c-d)^2 / (|C|+1) * ‖exp ((c-d)*log L)‖ at hl
  rw [log_exp,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Real.norm_eq_abs,abs_of_pos (exp_pos _),
    mul_pow] at hl
  field_simp at hl
  have hb : C * log L ^ 2 ≤ exp ((c-d) * log L) := by
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg (log L))]
  apply (mul_le_mul_of_nonneg_right hb (rate_pos L c).le).trans
  unfold rate
  rw [← exp_add]
  exact le_of_eq (by congr 1; ring)

theorem atom_approx : ∀ᶠ L in atTop, 99/100 ≤ Z w₀ (Y L) →
    ∀ q ∈ primes L, a w₀ L q ≤ rate L (63/16) := by
  filter_upwards [regular,log_absorb (exp 12 * 5) (show (63:ℝ)/16 < 4 by norm_num)]
    with L r h
  intro hz q hq
  have hz' : 0 < Z w₀ (Y L) := by linarith
  have hs := mem_primes.mp hq
  have hl := (hs.bounds r).1
  have hq' := (hs.mul_bound density hz').2
  have hb : a w₀ L q * (exp (-12) * L^4) ≤ 5 * log L ^ 2 := by
    refine (mul_le_mul_of_nonneg_left hl (a_nonneg density hz' q)).trans (hq'.trans ?_)
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [r.large,r.logYhi,mul_le_mul_of_nonneg_left hz (sq_nonneg (log L))]
  have hh : rate L 4 = (L^4)⁻¹ := by
    unfold rate
    rw [neg_mul,exp_neg,show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,exp_nat_mul,exp_log r.pos]
  apply le_trans _ h
  rw [hh]
  rw [exp_neg] at hb
  have hp := r.pos
  field_simp at hb ⊢
  linarith

def err (y t : ℝ) := log (2 + |t|) + log y ^ 2

theorem err_pos (y t : ℝ) : 0 ≤ err y t :=
  add_nonneg (log_nonneg (by linarith [abs_nonneg t])) (sq_nonneg _)

def Shape (C L : ℝ) : Prop :=
  99/100 ≤ Z w₀ (Y L) ∧ ∀ t : ℝ, |t| ≤ exp L →
    ‖phi w₀ (Y L) t - psi w₀ t‖ ≤ C * err (Y L) t * rate (Y L) (31/64)

theorem Y_rate {L : ℝ} (r : Regular L) :
    rate (Y L) (31/64) ≤ exp 4 * rate L (31/16) := by
  unfold rate
  rw [← exp_add,exp_le_exp]
  linarith [r.ylo,r.logY]

theorem shape_approx {C : ℝ} (hc : 0 < C) : ∀ᶠ L in atTop, Shape C L → Approx L := by
  filter_upwards [regular,atom_approx,
    log_absorb (C*17*exp 4) (by norm_num : (7:ℝ)/4 < 31/16),
    rate_absorb (4*C*3*exp 4) (by norm_num : (7:ℝ)/8 < 15/16),
    (isLittleO_pow_log_id_atTop (n := 2)).bound (show 0 < (1:ℝ)/16 by norm_num)]
    with L r ha hb hu he
  intro h
  simp only [Real.norm_eq_abs,id_eq,abs_of_pos r.pos,abs_of_nonneg (sq_nonneg (log L))] at he
  have hy : log (Y L)^2 ≤ 16 * log L^2 := by nlinarith [r.large,r.logYlo,r.logYhi]
  have hx : L ≤ exp L := by linarith [add_one_le_exp L]
  have hl : log L ≤ L := by linarith [log_le_sub_one_of_pos r.pos]
  refine ⟨h.1,ha h.1,?_,?_⟩
  · intro t ht
    have hh : err (Y L) t ≤ 17 * log L ^ 2 := by
      unfold err
      nlinarith [r.large,log_le_sub_one_of_pos (by linarith [abs_nonneg t] : 0 < 2+|t|)]
    refine (h.2 _ (ht.trans (hl.trans hx))).trans (le_trans ?_ hb)
    have h' := mul_le_mul (mul_le_mul_of_nonneg_left hh hc.le) (Y_rate r)
      (rate_pos _ _).le (by positivity)
    linarith
  · intro t ht
    have hh : err (Y L) t ≤ 3*L := by
      have hh : 2+|t| ≤ exp (L+1) := by
        rw [exp_add]
        nlinarith [add_one_le_exp 1,r.large]
      have h' := log_le_log (by linarith [abs_nonneg t] : 0 < 2+|t|) hh
      rw [log_exp] at h'
      unfold err
      linarith [r.large]
    apply (h.2 _ ht).trans
    have hlo := r.pos
    have h' := mul_le_mul (mul_le_mul_of_nonneg_left hh hc.le) (Y_rate r)
      (rate_pos _ _).le (by positivity)
    have hx : L * rate L (31/16) = rate L (15/16) := by
      nth_rw 1 [rate_L hlo]
      rw [rate_mul]
      norm_num
    rw [← hx] at hu
    linarith

def FixedStrip : Prop := RiemannHypothesis →
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ L in atTop, Shape C L

theorem prime_of_strip (h : FixedStrip) : PrimeEstimate := by
  intro rh
  obtain ⟨C,hC,h⟩ := h rh
  filter_upwards [h,shape_approx hC] with L hL hh
  exact hh hL

theorem strip_of_lemma3 (h : Lemma3) : FixedStrip := by
  intro rh
  obtain ⟨C,hC,h'⟩ := h rh w₀ density
  refine ⟨C,hC,?_⟩
  filter_upwards [normalizes density rh h,tendsto_Y.eventually h',regular] with L hn he r
  refine ⟨hn,?_⟩
  intro t _
  apply (he.2.2.2 t).trans
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC.le (err_pos _ _))
  have hp : 0 < Y L := exp_pos _
  rw [sqrt_eq_rpow,rpow_def_of_pos hp,← exp_neg,rate,exp_le_exp]
  linarith [r.logYlo]

theorem proposition2_of_strip (h : FixedStrip) : Proposition2 :=
  proposition2_of_prime (prime_of_strip h)

theorem proposition2_of_lemma3 (h : Lemma3) : Proposition2 :=
  proposition2_of_strip (strip_of_lemma3 h)

#print axioms proposition2_of_strip
#print axioms proposition2_of_lemma3
end CDHDLog.LocalMass
