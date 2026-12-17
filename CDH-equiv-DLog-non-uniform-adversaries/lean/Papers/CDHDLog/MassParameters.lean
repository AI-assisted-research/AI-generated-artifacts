import Analytics

/-! Section 3.2 of the supplied manuscript. Work with L = log X. -/
noncomputable section
namespace CDHDLog.LocalMass
open Filter Real

def h₀ (L : ℝ) := 4 * log (L / 2) - 4
def k (L : ℝ) : ℕ := ⌈L / h₀ L⌉₊
def Y (L : ℝ) := exp (L / k L)
def delta (L : ℝ) := exp (-L/4) / 4

structure Regular (L : ℝ) : Prop where
  large : 100 ≤ log L
  pos : 0 < L
  lower : 256 * log L ≤ (k L : ℝ)
  upper : (k L : ℝ) ≤ L
  ylo : 4 * log L - 8 ≤ L / k L
  yhi : L / k L ≤ h₀ L

theorem regular : ∀ᶠ L in atTop, Regular L := by
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop (100 : ℝ)),
    eventually_gt_atTop (0 : ℝ),
    (isLittleO_pow_log_id_atTop (n := 2)).bound (show 0 < (1:ℝ) / 1024 by norm_num)]
    with L h hlo hsq
  change 100 ≤ log L at h
  simp only [Real.norm_eq_abs, id_eq, abs_of_pos hlo, abs_of_nonneg (sq_nonneg (log L))] at hsq
  have hh : 4 * log L - 7 ≤ h₀ L ∧ h₀ L ≤ 4 * log L := by
    unfold h₀
    rw [log_div hlo.ne' (by norm_num)]
    constructor <;> linarith [log_two_lt_d9, log_pos (show (1:ℝ) < 2 by norm_num)]
  have hp : 0 < h₀ L := by linarith
  have hc : L ≤ k L * h₀ L := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have hc' : (k L : ℝ) * h₀ L ≤ L + h₀ L := by
    have := (Nat.ceil_lt_add_one (div_nonneg hlo.le hp.le)).le
    rw [← div_self hp.ne', ← add_div, le_div_iff₀ hp] at this
    exact this
  have hk : 256 * log L ≤ k L := by
    apply (mul_le_mul_iff_left₀ (show 0 < log L by linarith)).mp
    nlinarith [mul_le_mul_of_nonneg_left hh.2 (Nat.cast_nonneg (α := ℝ) (k L))]
  have hkp : 0 < (k L : ℝ) := by linarith
  refine ⟨h,hlo,hk,?_,(le_div_iff₀ hkp).mpr ?_, (div_le_iff₀ hkp).mpr (by linarith)⟩
  · nlinarith [mul_le_mul_of_nonneg_left (show 2 ≤ h₀ L by linarith) hkp.le]
  · nlinarith [mul_le_mul_of_nonneg_left hh.1 hkp.le]

variable {L : ℝ}

theorem Regular.kpos (r : Regular L) : 0 < (k L : ℝ) := by linarith [r.lower,r.large]
theorem Regular.logY (_r : Regular L) : log (Y L) = L / k L := log_exp _
theorem Regular.exact (r : Regular L) : k L * log (Y L) = L := by
  rw [r.logY, mul_div_cancel₀ _ r.kpos.ne']
theorem Regular.small (r : Regular L) : delta L ≤ 1/4 := by
  unfold delta
  exact div_le_div_of_nonneg_right (exp_le_one_iff.mpr (by linarith [r.pos])) (by norm_num)
theorem Regular.logYlo (r : Regular L) : 392 ≤ log (Y L) := by
  rw [r.logY]
  linarith [r.ylo,r.large]

theorem Regular.logYhi (r : Regular L) : log (Y L) ≤ 4 * log L := by
  rw [r.logY]
  have h := r.yhi
  unfold h₀ at h
  rw [log_div r.pos.ne' (by norm_num)] at h
  linarith [log_pos (show (1:ℝ) < 2 by norm_num)]

theorem Regular.exp_lower (r : Regular L) : L / 8 ≤ exp (log (Y L) / 4) := by
  have he : exp 2 ≤ 8 := by
    rw [show (2 : ℝ) = 1+1 by norm_num, exp_add]
    nlinarith [exp_one_lt_d9, exp_pos 1]
  calc
    _ ≤ L / exp 2 := div_le_div_of_nonneg_left r.pos.le (exp_pos _) he
    _ = exp (log L - 2) := by rw [exp_sub, exp_log r.pos]
    _ ≤ _ := exp_le_exp.mpr (by rw [r.logY]; linarith [r.ylo])

theorem tendsto_Y : Tendsto Y atTop atTop := by
  apply tendsto_exp_atTop.comp
    (show Tendsto (fun L => L / (k L : ℝ)) atTop atTop from ?_)
  apply tendsto_atTop.2
  intro b
  filter_upwards [regular, tendsto_log_atTop.eventually (eventually_ge_atTop ((b+8)/4))]
    with L r h
  change (b+8)/4 ≤ log L at h
  linarith [r.ylo]

end CDHDLog.LocalMass
