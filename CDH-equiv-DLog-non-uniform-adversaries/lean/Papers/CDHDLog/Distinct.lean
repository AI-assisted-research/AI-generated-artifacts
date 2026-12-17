import Mass
import Density

/-! Section 3.2, equation (2). The elementary symmetric function expanded
as a sum over subsets. All prime sums have an explicit finite cutoff. -/
noncomputable section
namespace CDHDLog.LocalMass
open Finset Real

def primes (L : ℝ) : Finset ℕ := by
  classical
  exact (range (⌈exp (log (Y L) + 4)⌉₊ + 1)).filter (supported L)

theorem mem_primes {L : ℝ} {q : ℕ} : q ∈ primes L ↔ supported L q := by
  classical
  unfold primes
  rw [mem_filter,and_iff_right_iff_imp]
  intro h
  have hb : (q : ℝ) ≤ exp (log (Y L) + 4) := by
    simpa [exp_log (Nat.cast_pos.mpr h.1.pos : 0 < (q:ℝ))] using exp_le_exp.mpr h.logbounds.2
  rw [mem_range]
  exact Nat.lt_succ_of_le (Nat.cast_le.mp (hb.trans (Nat.le_ceil _)))

variable {L : ℝ} {w : ℝ → ℝ}
theorem off_support (hw : Density w) {q : ℕ} (h : q ∉ primes L) : weight w (Y L) q = 0 := by
  unfold weight
  split_ifs with hp
  · have hh : w (offset (Y L) q) = 0 := by
      by_contra ht
      have := hw.support (subset_tsupport _ (Function.mem_support.mpr ht))
      exact h (mem_primes.mpr ⟨hp, abs_le.mpr ⟨this.1.le, this.2.le⟩⟩)
    rw [hh,mul_zero]
  · rfl

def a (w : ℝ → ℝ) (L : ℝ) (q : ℕ) := weight w (Y L) q / Z w (Y L)
def z (w : ℝ → ℝ) (L t : ℝ) (q : ℕ) : ℂ := a w L q * phase t (offset (Y L) q)

theorem sum_a (hw : Density w) (hz : 0 < Z w (Y L)) :
    ∑ q ∈ primes L, a w L q = 1 := by
  unfold a
  have hZ : Z w (Y L) = ∑ q ∈ primes L, weight w (Y L) q := tsum_eq_sum (fun q hq => off_support hw hq)
  rw [← sum_div, ← hZ]
  exact div_self hz.ne'

theorem a_nonneg (hw : Density w) (hz : 0 < Z w (Y L)) (q : ℕ) :
    0 ≤ a w L q := by
  unfold a weight
  split_ifs with h
  · have hq := log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast h.one_le)
    have hh := hw.nonneg (offset (Y L) q)
    positivity
  · simp

theorem sum_z (hw : Density w) (L t : ℝ) :
    ∑ q ∈ primes L, z w L t q = phi w (Y L) t := by
  unfold phi
  symm
  exact tsum_eq_sum (s := primes L) (by intro q hq; simp [off_support hw hq])

theorem norm_phase (t u : ℝ) : ‖phase t u‖ = 1 := by
  unfold phase
  rw [show Complex.I * (t : ℂ) * u = ((t * u : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem norm_z (hw : Density w) (hz : 0 < Z w (Y L)) (t : ℝ) (q : ℕ) :
    ‖z w L t q‖ = a w L q := by
  rw [z,norm_mul,norm_phase,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (a_nonneg hw hz q)]

def displacement (L : ℝ) (S : Finset ℕ) := ∑ q ∈ S, offset (Y L) q
def F (w : ℝ → ℝ) (L t : ℝ) : ℂ :=
  ∑ S ∈ (primes L).powersetCard (k L), (atom w L S : ℂ) * phase t (displacement L S)

theorem distinct_transform (w : ℝ → ℝ) (L t : ℝ) :
    F w L t = (k L).factorial * ∑ S ∈ (primes L).powersetCard (k L), ∏ q ∈ S, z w L t q := by
  unfold F
  rw [mul_sum]
  apply sum_congr rfl
  intro S _
  unfold z a atom phase displacement
  rw [prod_mul_distrib,Complex.ofReal_mul,Complex.ofReal_prod,Complex.ofReal_sum,
    mul_sum,Complex.exp_sum,mul_assoc]
  simp

#print axioms distinct_transform
end CDHDLog.LocalMass
