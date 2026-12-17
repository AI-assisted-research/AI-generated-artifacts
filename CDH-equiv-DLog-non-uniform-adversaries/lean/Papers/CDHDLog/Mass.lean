import MassAtoms

/-! Section 3.2, pp. 3–5. Derive Proposition 2 from a lower bound for
the mass of distinct draws, with no counting hypothesis. -/
noncomputable section
namespace CDHDLog.LocalMass
open Finset Filter Real

/-- The probability retained in [−Δ,Δ], without renormalizing after
removing repetitions. `T` can contain any subfamily of the local sets. -/
def Retained (w : ℝ → ℝ) (C L : ℝ) : Prop :=
  ∃ T : Finset (Finset ℕ), (∀ S ∈ T, Local L S) ∧
    C * delta L / √(k L : ℝ) ≤ ∑ S ∈ T, atom w L S

variable {L C : ℝ} {w : ℝ → ℝ}

theorem count_exponent (r : Regular L) (hc : 0 < C) (hC : log (8 / C) ≤ log L) :
    √(exp L) * exp ((1/32) * L / log L) * (2 * exp (-3 * L / 4 - k L / 4))
      ≤ C * delta L / √(k L : ℝ) := by
  have hk := r.kpos
  have hl := r.large
  have hk' := log_le_log hk r.upper
  have h : (1 / 32 : ℝ) * L / log L ≤ (k L : ℝ) / 8 := by
    apply (div_le_iff₀ (show 0 < log L by linarith)).mpr
    nlinarith [mul_le_mul_of_nonneg_left r.logYhi hk.le,r.exact]
  unfold delta
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (exp_pos _).ne',
    log_sqrt (exp_pos _).le, log_exp, log_exp, log_mul (by norm_num) (exp_pos _).ne',log_exp,
    log_div (by positivity) (by positivity), log_sqrt hk.le, log_mul hc.ne' (by positivity),
    log_div (exp_pos _).ne' (by norm_num),log_exp]
  rw [log_div (by norm_num) hc.ne',show (8:ℝ) = 2 * 4 from by norm_num,
      log_mul (by norm_num) (by norm_num)] at hC
  linarith [r.lower]

theorem many (r : Regular L) (hw : Density w) (hz : 99/100 ≤ Z w (Y L))
    (hc : 0 < C) (hC : log (8 / C) ≤ log L) (hm : Retained w C L) :
    ∃ ms : Finset ℕ, (∀ m ∈ ms, eligible (exp (-12)) (exp L) m) ∧
      √(exp L) * exp ((1/32) * L / log L) ≤ (ms.card : ℝ) := by
  obtain ⟨T,ht,hu⟩ := hm
  refine ⟨T.image product, ?_, ?_⟩
  · intro m hm
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hm
    exact (ht S hS).eligible r
  · have hinj : Set.InjOn product T := by
      intro A hA B hB he
      rw [← (ht A hA).factors, ← (ht B hB).factors, he]
    rw [card_image_of_injOn hinj]
    apply (mul_le_mul_iff_left₀ (show 0 < 2 * exp (-3 * L / 4 - k L / 4) by positivity)).mp
    refine (count_exponent r hc hC).trans (hu.trans ?_)
    simpa only [sum_const,nsmul_eq_mul] using
      sum_le_sum (s := T) (fun S hS => atom_bound r hw hz (ht S hS))

theorem abundance_of_retained (hw : Density w) (hc : 0 < C)
    (h : ∀ᶠ L in atTop, 99/100 ≤ Z w (Y L) ∧ Retained w C L) :
    abundance (exp (-12)) := by
  refine ⟨1/32,by norm_num,?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ),tendsto_log_atTop.eventually regular,
    tendsto_log_atTop.eventually h,tendsto_log_atTop.eventually
      (tendsto_log_atTop.eventually (eventually_ge_atTop (log (8/C))))] with X hx r hh hC
  have h' := many r hw hh.1 hc hC hh.2
  rwa [exp_log hx] at h'

/-- The remaining analytic input. The normalization threshold follows
from Lemma 3. The lower bound is the local estimate leading into p. 5. -/
def LocalEstimate : Prop :=
  RiemannHypothesis → ∃ w, Density w ∧ ∃ C : ℝ, 0 < C ∧
    ∀ᶠ L in atTop, 99/100 ≤ Z w (Y L) ∧ Retained w C L

theorem proposition2_of_local (h : LocalEstimate) : Proposition2 := by
  intro rh
  obtain ⟨w,hw,C,hC,h⟩ := h rh
  exact ⟨exp (-12), exp_pos _, abundance_of_retained hw hC h⟩

#print axioms proposition2_of_local
end CDHDLog.LocalMass
