import Distinct

/-! Section 3.2, equation (3), in the Fourier convention of Mathlib.
The variable of integration u satisfies t = 2πu/Δ. -/
noncomputable section
namespace CDHDLog.LocalMass
open Finset Filter MeasureTheory Real
open scoped FourierTransform ContDiff

def test : ContDiffBump (0:ℝ) := ⟨1/2, 3/4, by norm_num, by norm_num⟩
def W : ℝ → ℝ := test.normed volume

theorem W_density : 0 ≤ W ∧ (∫ x, W x) = 1 ∧ ∀ x, W (-x) = W x :=
  ⟨test.nonneg_normed, test.integral_normed, test.normed_neg⟩

theorem W_bound (x : ℝ) : W x ≤ 1 := by
  have hh := test.normed_le_div_measure_closedBall_rIn volume x
  rw [Measure.real,Real.volume_closedBall] at hh
  norm_num [test] at hh
  exact hh

theorem W_out {x : ℝ} (h : 1 ≤ |x|) : W x = 0 := by
  have ht : test.rOut ≤ dist x 0 := by
    rw [Real.dist_eq,sub_zero]
    change 3/4 ≤ |x|
    linarith
  unfold W
  rw [test.normed_def,test.zero_of_le_dist ht,zero_div]

def window : SchwartzMap ℝ ℂ :=
  (test.hasCompactSupport_normed (μ := volume) |>.comp_left (g := Complex.ofReal) (by simp))
    |>.toSchwartzMap (Complex.ofRealCLM.contDiff.comp test.contDiff_normed)

def kernel : ℝ → ℂ := 𝓕 (window : ℝ → ℂ)
def freq (L u : ℝ) := 2 * π * u / delta L

theorem integrable_kernel : Integrable kernel := by
  unfold kernel
  rw [← SchwartzMap.fourier_coe]
  exact (𝓕 window).integrable

theorem integrable_phase (L x : ℝ) :
    Integrable fun u => phase (freq L u) x * kernel u := by
  apply integrable_kernel.bdd_mul (c := 1)
  · apply Continuous.aestronglyMeasurable
    unfold phase freq
    fun_prop
  · exact Eventually.of_forall (fun u => (norm_phase _ _).le)

theorem invert (L x : ℝ) :
    (∫ u, phase (freq L u) x * kernel u) = (W (x / delta L) : ℂ) := by
  have he := congrFun (window.continuous.fourierInv_fourier_eq window.integrable integrable_kernel) (x / delta L)
  change 𝓕⁻ kernel (x / delta L) = (W (x / delta L) : ℂ) at he
  rw [← he, Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards with u
  rw [smul_eq_mul,Real.inner_apply]
  unfold phase freq kernel
  congr 2
  push_cast
  ring

def average (w : ℝ → ℝ) (L : ℝ) := (∫ u, F w L (freq L u) * kernel u).re

theorem inversion (w : ℝ → ℝ) (L : ℝ) :
    average w L = ∑ S ∈ (primes L).powersetCard (k L),
      atom w L S * W (displacement L S / delta L) := by
  have hh (S : Finset ℕ) := (integrable_phase L (displacement L S)).const_mul (atom w L S : ℂ)
  unfold average F
  simp_rw [sum_mul,mul_assoc]
  rw [integral_finsetSum _ (fun S _ => hh S),Complex.re_sum]
  apply sum_congr rfl
  intro S _
  rw [integral_const_mul, invert, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem retained_of_fourier {w : ℝ → ℝ} {C L : ℝ} (hw : Density w) (hz : 0 < Z w (Y L))
    (h : C * delta L / √(k L : ℝ) ≤ average w L) : Retained w C L := by
  let T := (primes L).powersetCard (k L)
  refine ⟨T.filter (fun S => |displacement L S| ≤ delta L), ?_, ?_⟩
  · intro S hS
    obtain ⟨hS,hd⟩ := mem_filter.mp hS
    obtain ⟨hs,hk⟩ := mem_powersetCard.mp hS
    exact ⟨hk,fun q hq => mem_primes.mp (hs hq),hd⟩
  · refine h.trans ?_
    rw [inversion, sum_filter]
    refine sum_le_sum (fun S _ => ?_)
    split_ifs with hs
    · exact mul_le_of_le_one_right (atom_nonneg hw hz) (W_bound _)
    · have hp : 0 < delta L := by unfold delta; positivity
      have hb : 1 ≤ |displacement L S / delta L| := by
        rw [abs_div,abs_of_pos hp,le_div_iff₀ hp,one_mul]
        exact (lt_of_not_ge hs).le
      rw [W_out hb,mul_zero]

/-- A lower bound in the Fourier convention of equation (3).
Its proof would follow from the low-frequency main term and high-frequency
error bounds on p. 4. -/
def FourierEstimate : Prop :=
  RiemannHypothesis → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ L in atTop, C * delta L / √(k L : ℝ) ≤ average w₀ L

theorem local_of_fourier (an : Lemma3) (est : FourierEstimate) : LocalEstimate := by
  intro rh
  obtain ⟨C,hC,h⟩ := est rh
  refine ⟨w₀,density,C,hC,?_⟩
  filter_upwards [normalizes density rh an,h] with L hz hL
  exact ⟨hz,retained_of_fourier density (by linarith) hL⟩

theorem proposition2_of_fourier (an : Lemma3) (est : FourierEstimate) : Proposition2 :=
  proposition2_of_local (local_of_fourier an est)

#print axioms inversion
#print axioms proposition2_of_fourier
end CDHDLog.LocalMass
