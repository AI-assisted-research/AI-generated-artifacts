import Recovery

/-! Quadratic character sieve from p. 6, equations (5) and (6).
The remaining external character estimate is stated as a proposition.
All finite combinatorics in the sieve are internal. -/
noncomputable section
namespace CDHDLog
open Finset Polynomial
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {ι : Type}

/-- The real-valued quadratic character, including its value at zero. -/
def chi (z : ZMod p) : ℝ := quadraticChar (ZMod p) z

/-- Equation (5), the Weil character-sum bound cited in the PDF as [7,
Theorem 5.41]. No proof of this external input is assumed by the kernel. -/
def Weil : Prop :=
  ∀ p : ℕ, ∀ [Fact p.Prime], p ≠ 2 → ∀ f : Pol p, Squarefree f → 1 ≤ f.natDegree →
    |∑ z : ZMod p, chi (f.eval z)| ≤ ((f.natDegree : ℝ) - 1) * Real.sqrt p

namespace Character

theorem chi_square {x : ZMod p} (hx : x ≠ 0) (hs : IsSquare x) : chi x = 1 := by
  simp [chi, (quadraticChar_one_iff_isSquare hx).mpr hs]

theorem chi_nonsquare {x : ZMod p} (hs : ¬IsSquare x) : chi x = -1 := by
  simp [chi, quadraticChar_neg_one_iff_not_isSquare.mpr hs]

theorem chi_abs (x : ZMod p) : |chi x| ≤ 1 := by
  by_cases hx : x = 0
  · simp [chi,hx]
  rcases quadraticChar_dichotomy hx with h|h <;> simp [chi,h]

theorem total_size (I : Finset ι) :
    (∑ A ∈ I.powerset, (A.card : ℝ)) = (2:ℝ)^I.card * I.card / 2 := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_powerset_insert ha, card_insert_of_notMem ha]
    have h : ∑ A ∈ s.powerset, ((insert a A).card : ℝ) =
        ∑ A ∈ s.powerset, ((A.card : ℝ) + 1) := by
      refine sum_congr rfl fun A hA => ?_
      rw [card_insert_of_notMem (fun e => ha (mem_powerset.mp hA e))]
      push_cast
      rfl
    rw [h, sum_add_distrib, ih, sum_const, card_powerset, nsmul_eq_mul]
    push_cast
    ring

/-- A nonempty subproduct contributes at most d |A| √p. -/
theorem subproduct (hw : Weil) (hp : p ≠ 2) (F : ι → Pol p)
    (d : ℕ) (hd : 1 ≤ d) (deg : ∀ i, (F i).natDegree = d)
    (sq : ∀ i, Squarefree (F i))
    (cop : Pairwise fun i j => IsCoprime (F i) (F j))
    (s : ℝ) (hs : |s| = 1) (A : Finset ι) :
    (∑ z : ZMod p, ∏ i ∈ A, (s * chi ((F i).eval z))) ≤
      (if A = ∅ then (p : ℝ) else 0) + A.card * ((d : ℝ) * Real.sqrt p) := by
  by_cases ha : A = ∅
  · simp [ha, ZMod.card]
  rw [ite_eq_right ha, zero_add]
  have hsf : Squarefree (∏ i ∈ A, F i) :=
    squarefree_prod_of_pairwise_isCoprime
      (fun _ _ _ _ h => (cop h).isRelPrime) (fun i _ => sq i)
  have he : (∏ i ∈ A, F i).natDegree = A.card * d := by
    rw [natDegree_prod _ _ (fun i _ => (sq i).ne_zero)]
    simp [deg]
  have hl := hw p hp _ hsf (by rw [he]; exact Nat.mul_pos (card_pos.mpr (nonempty_iff_ne_empty.mpr ha)) hd)
  rw [he, Nat.cast_mul] at hl
  have hc (z : ZMod p) : (∏ i ∈ A, (s * chi ((F i).eval z))) =
      s^A.card * chi ((∏ i ∈ A, F i).eval z) := by
    simp [prod_mul_distrib, chi, eval_prod, map_prod]
  simp_rw [hc]
  rw [← Finset.mul_sum]
  apply le_trans (le_abs_self _)
  rw [abs_mul, abs_pow, hs, one_pow, one_mul]
  exact hl.trans (by linarith [Real.sqrt_nonneg (p:ℝ)])

/-- Simultaneous all-positive or all-negative sign patterns, with the
half factor from summing subset sizes. -/
theorem sieve (hw : Weil) (hp : p ≠ 2) (F : ι → Pol p)
    (d : ℕ) (hd : 1 ≤ d) (deg : ∀ i, (F i).natDegree = d)
    (sq : ∀ i, Squarefree (F i))
    (cop : Pairwise fun i j => IsCoprime (F i) (F j))
    (s : ℝ) (hs : |s| = 1) (I : Finset ι) (V : Finset (ZMod p))
    (hv : ∀ z ∈ V, ∀ i ∈ I, chi ((F i).eval z) = s) :
    (V.card : ℝ) ≤ p / (2:ℝ)^I.card + (d : ℝ) * I.card * Real.sqrt p / 2 := by
  let w (z : ZMod p) (i : ι) := 1 + s * chi ((F i).eval z)
  have nn (z : ZMod p) (i : ι) : 0 ≤ w z i := by
    have hu := chi_abs ((F i).eval z)
    have h : |s * chi ((F i).eval z)| ≤ 1 := by rw [abs_mul, hs, one_mul]; exact hu
    unfold w
    linarith [(abs_le.mp h).1]
  have he : (V.card : ℝ) * 2^I.card ≤
      (p:ℝ) + ((2:ℝ)^I.card * I.card / 2) * (d * Real.sqrt p) := by
    calc
      _ = ∑ z ∈ V, ∏ i ∈ I, w z i := by
        have hsq : s*s = 1 := by rw [← pow_two, ← sq_abs, hs, one_pow]
        rw [← nsmul_eq_mul, ← sum_const]
        refine sum_congr rfl fun z hz => ?_
        rw [← prod_const]
        exact prod_congr rfl fun i hi => by unfold w; rw [hv z hz i hi, hsq]; norm_num
      _ ≤ ∑ z : ZMod p, ∏ i ∈ I, w z i :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => prod_nonneg fun i _ => nn z i)
      _ = ∑ A ∈ I.powerset, ∑ z : ZMod p, ∏ i ∈ A, (s * chi ((F i).eval z)) := by
        unfold w
        simp_rw [prod_one_add]
        rw [sum_comm]
      _ ≤ ∑ A ∈ I.powerset, ((if A = ∅ then (p:ℝ) else 0) +
            A.card * ((d:ℝ) * Real.sqrt p)) :=
        sum_le_sum fun A _ => subproduct hw hp F d hd deg sq cop s hs A
      _ = _ := by
        rw [sum_add_distrib, ← sum_mul, total_size]
        simp
  rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
  linarith

end Character
end CDHDLog
