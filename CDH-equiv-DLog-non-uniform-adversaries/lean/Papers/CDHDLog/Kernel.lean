import MassFourier

/-! A positive weight for §3.2. Convolving the test with itself and
rescaling makes its Fourier transform a nonnegative Schwartz function. -/
noncomputable section
namespace CDHDLog.LocalMass
open Finset Filter MeasureTheory Real
open scoped FourierTransform ComplexConjugate

theorem kernel_real (u : ℝ) : conj (kernel u) = kernel u := by
  unfold kernel
  rw [Real.fourier_eq',← integral_conj]
  conv_rhs => rw [← integral_neg_eq_self]
  apply integral_congr_ae
  filter_upwards with x
  simp only [smul_eq_mul, map_mul,← Complex.exp_conj,Complex.conj_ofReal,Complex.conj_I,
    Real.inner_apply]
  change Complex.exp _ * conj (W x : ℂ) = Complex.exp _ * (W (-x) : ℂ)
  rw [W_density.2.2,Complex.conj_ofReal]
  congr 2
  push_cast
  ring

def κ (u : ℝ) := ‖kernel u‖^2
def ν (L u : ℝ) := 2 * freq L u
def conv : SchwartzMap ℝ ℂ := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) window window

theorem κ_eq (u : ℝ) : (κ u : ℂ) = 𝓕 (conv : ℝ → ℂ) u := by
  rw [← SchwartzMap.fourier_coe]
  unfold conv
  rw [SchwartzMap.fourier_convolution_apply,Real.fourier_mul_convolution_eq
    window.integrable window.integrable]
  change ((‖kernel u‖^2 : ℝ):ℂ) = kernel u * kernel u
  rw [Complex.ofReal_pow,← Complex.mul_conj',kernel_real]

theorem κ_nonneg (u : ℝ) : 0 ≤ κ u := sq_nonneg _

theorem κ_complex : (fun u => (κ u:ℂ)) = ⇑(𝓕 conv : SchwartzMap ℝ ℂ) := by
  rw [SchwartzMap.fourier_coe]
  exact funext κ_eq

theorem κ_int : Integrable κ := by
  have ht : Integrable fun u => (κ u : ℂ) := by rw [κ_complex]; exact (𝓕 conv).integrable
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (κ_nonneg _)] using ht.norm

theorem κ_moment : Integrable (fun u : ℝ => |u| * κ u) := by
  have ht := (𝓕 conv : SchwartzMap ℝ ℂ).integrable_pow_mul volume 1
  rw [← κ_complex] at ht
  simpa only [pow_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (κ_nonneg _)] using ht

theorem κ_cont : Continuous κ := by
  have ht : Continuous fun u => (κ u : ℂ) := by rw [κ_complex]; exact (𝓕 conv).continuous
  exact Complex.continuous_re.comp ht

theorem κ_zero : κ 0 = 1 := by
  have hk : kernel 0 = 1 := by
    unfold kernel
    rw [Real.fourier_eq']
    simp only [Real.inner_apply,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_smul]
    change (∫ x, (W x : ℂ)) = 1
    rw [integral_complex_ofReal, W_density.2.1,Complex.ofReal_one]
  rw [κ,hk,norm_one,one_pow]

def P (x : ℝ) := ∫ u, W u * W (x-u)

theorem P_le (x : ℝ) : P x ≤ 1 := by
  have hi : Integrable W := test.integrable_normed
  have ht : Integrable (fun u => W (x-u) * W u) := by
    apply hi.bdd_mul (c := 1)
    · apply Continuous.aestronglyMeasurable
      exact test.continuous_normed.comp (continuous_const.sub continuous_id)
    · exact Eventually.of_forall (fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (W_density.1 _)]
        exact W_bound _)
  unfold P
  conv_lhs => arg 2; ext u; rw [mul_comm]
  exact (integral_mono ht hi (fun u => mul_le_of_le_one_left (W_density.1 _) (W_bound _))).trans
    W_density.2.1.le

theorem P_out {x : ℝ} (hx : 2 ≤ |x|) : P x = 0 := by
  have hz : (fun u => W u * W (x-u)) = 0 := by
    funext u
    by_cases h : 1 ≤ |u|
    · rw [W_out h,zero_mul]; rfl
    · have h' : 1 ≤ |x-u| := by linarith [abs_sub_abs_le_abs_sub x u]
      rw [W_out h',mul_zero]; rfl
  unfold P
  simp [hz]

theorem κ_phase (L x : ℝ) :
    Integrable fun u => phase (ν L u) x * (κ u : ℂ) := by
  apply κ_int.ofReal.bdd_mul (c := 1)
  · apply Continuous.aestronglyMeasurable
    unfold phase ν freq
    fun_prop
  · exact Eventually.of_forall (fun u => (norm_phase _ _).le)

theorem κ_invert (L x : ℝ) :
    (∫ u, phase (ν L u) x * (κ u : ℂ)) = (P (2 * x / delta L) : ℂ) := by
  have hi : Integrable (𝓕 (conv : ℝ → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 conv).integrable
  have he := congrFun (conv.continuous.fourierInv_fourier_eq conv.integrable hi) (2 * x / delta L)
  have hc (z : ℝ) : conv z = (P z : ℂ) := by
    unfold conv P
    rw [SchwartzMap.convolution_apply,← integral_complex_ofReal]
    unfold MeasureTheory.convolution
    apply integral_congr_ae
    filter_upwards with u
    rw [Complex.ofReal_mul]
    rfl
  rw [← hc,← he,Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards with u
  rw [smul_eq_mul,Real.inner_apply,κ_eq]
  unfold phase ν freq
  congr 2
  push_cast
  ring

#print axioms κ_invert
#print axioms κ_moment
end CDHDLog.LocalMass
