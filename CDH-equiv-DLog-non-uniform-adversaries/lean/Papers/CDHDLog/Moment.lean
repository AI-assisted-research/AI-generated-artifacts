import Kernel
import Separation

/-! A diagonal moment estimate for the high-frequency argument of §3.2.
The compactly supported inverse transform kills every off-diagonal term. -/
noncomputable section
namespace CDHDLog.LocalMass
open Finset Filter MeasureTheory Real
open scoped ComplexConjugate

theorem κ_finite {ι : Type} (L : ℝ) (s : Finset ι) (b x : ι → ℝ) :
    (∫ u, (∑ i ∈ s, (b i : ℂ) * phase (ν L u) (x i)) * (κ u:ℂ)) =
    ((∑ i ∈ s, b i * P (2 * x i / delta L) : ℝ):ℂ) := by
  have hh (i : ι) := (κ_phase L (x i)).const_mul (b i : ℂ)
  simp_rw [sum_mul,mul_assoc]
  rw [integral_finsetSum _ (fun i _ => hh i),Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [integral_const_mul,κ_invert,Complex.ofReal_mul]

theorem κ_out {x L : ℝ} (h : delta L ≤ |x|) : P (2 * x / delta L) = 0 := by
  have hp : 0 < delta L := by unfold delta; positivity
  apply P_out
  rw [abs_div,abs_of_pos hp,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),le_div_iff₀ hp]
  linarith

variable {L : ℝ} {w : ℝ → ℝ} {A : ℝ} {r : ℕ}

theorem retained_of_κ {C : ℝ} (hw : Density w) (hz : 0 < Z w (Y L))
    (h : C * delta L / √(k L : ℝ) ≤ (∫ u, F w L (ν L u) * (κ u:ℂ)).re) :
    Retained w C L := by
  let T := (primes L).powersetCard (k L)
  refine ⟨T.filter (fun S => |displacement L S| ≤ delta L), ?_, ?_⟩
  · intro S hS
    obtain ⟨hS,hd⟩ := mem_filter.mp hS
    obtain ⟨hs,hk⟩ := mem_powersetCard.mp hS
    exact ⟨hk,fun q hq => mem_primes.mp (hs hq),hd⟩
  · refine h.trans ?_
    unfold F
    rw [κ_finite,Complex.ofReal_re, sum_filter]
    refine sum_le_sum (fun S _ => ?_)
    split_ifs with hs
    · exact mul_le_of_le_one_right (atom_nonneg hw hz) (P_le _)
    · rw [κ_out (lt_of_not_ge hs).le,mul_zero]

theorem phase_sub (t x y : ℝ) : phase t (x-y) = phase t x * conj (phase t y) := by
  unfold phase
  rw [← Complex.exp_conj,← Complex.exp_add,map_mul,map_mul,Complex.conj_I,
    Complex.conj_ofReal,Complex.conj_ofReal,Complex.ofReal_sub]
  congr 1
  ring

theorem phi_square (hw : Density w) (L t : ℝ) (r : ℕ) :
    ((‖phi w (Y L) t‖^(2*r):ℝ):ℂ) =
      ∑ pair ∈ draws L r ×ˢ draws L r,
        ((m w L pair.1 * m w L pair.2 : ℝ):ℂ) *
        phase t (shift L r pair.1 - shift L r pair.2) := by
  rw [mul_comm 2,pow_mul,← norm_pow,Complex.ofReal_pow,← Complex.mul_conj',phi_power hw,
    map_sum,sum_mul_sum,sum_product]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro u _
  dsimp only
  rw [map_mul,Complex.conj_ofReal,Complex.ofReal_mul,phase_sub]
  ring

theorem moment (h : Regular L) (hr : 8*r ≤ k L) (hw : Density w) (hz : 0 < Z w (Y L))
    (hp : 0 ≤ A) (ha : ∀ q ∈ primes L, a w L q ≤ A) :
    (∫ u, ‖phi w (Y L) (ν L u)‖^(2*r) * κ u) ≤ r.factorial * A^r := by
  have he : (∫ u, ‖phi w (Y L) (ν L u)‖^(2*r) * κ u) =
      ∑ pair ∈ draws L r ×ˢ draws L r, (m w L pair.1 * m w L pair.2) *
        P (2 * (shift L r pair.1 - shift L r pair.2) / delta L) := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    simp_rw [Complex.ofReal_mul (‖_‖^_ : ℝ),phi_square hw]
    exact κ_finite L (draws L r ×ˢ draws L r) (fun pair => m w L pair.1 * m w L pair.2)
      (fun pair => shift L r pair.1 - shift L r pair.2)
  rw [he,sum_product]
  calc
    _ ≤ ∑ l ∈ draws L r, (m w L l * (r.factorial * A^r)) := by
      apply sum_le_sum
      intro l hl
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (fiber_bound hw hz hp ha hl) (m_nonneg hw hz _))
      rw [sum_filter,mul_sum]
      apply sum_le_sum
      intro t ht
      dsimp only
      split_ifs with heq
      · exact mul_le_of_le_one_right (mul_nonneg (m_nonneg hw hz _) (m_nonneg hw hz _)) (P_le _)
      · rw [κ_out (separation h hr hl ht (Ne.symm heq)),mul_zero,mul_zero]
    _ = _ := by rw [← sum_mul,m_sum hw hz,one_mul]

#print axioms retained_of_κ
#print axioms moment
end CDHDLog.LocalMass
