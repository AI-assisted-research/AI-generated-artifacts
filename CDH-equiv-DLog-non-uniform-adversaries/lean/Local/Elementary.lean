import Estimates
import Stepanov

/-! Eliminate the external character-sum input from the recovery argument.
Use half the available tests and the elementary Stepanov bound. The
resulting count still fits the 3ℓ√p budget of the coordinate selection. -/
noncomputable section
namespace CDHDLog
open Finset Polynomial Filter
open scoped Classical
namespace Character
variable {p : ℕ} [Fact p.Prime] {ι : Type}

theorem step_term [DecidableEq ι] (hp : 8 ≤ p.sqrt) (F : ι → Pol p)
    (d : ℕ) (hd : 1 ≤ d) (deg : ∀ i, (F i).natDegree = d)
    (sf : ∀ i, Squarefree (F i))
    (cop : Pairwise fun i j => IsCoprime (F i) (F j))
    (s : ℝ) (hs : |s| = 1) (A : Finset ι) (hA : 4*(A.card*d) ≤ p.sqrt) :
    (∑ z : ZMod p, ∏ i ∈ A, (s * chi ((F i).eval z))) ≤
      (if A = ∅ then (p : ℝ) else 0) +
        (A.card * (2*(d : ℝ)) + 6) * Real.sqrt p := by
  by_cases ha : A = ∅
  · simp [ha, ZMod.card]
  rw [ite_eq_right ha, zero_add]
  have hsf : Squarefree (∏ i ∈ A, F i) :=
    squarefree_prod_of_pairwise_isCoprime
      (fun _ _ _ _ h => (cop h).isRelPrime) (fun i _ => sf i)
  have he : (∏ i ∈ A, F i).natDegree = A.card * d := by
    rw [natDegree_prod _ _ (fun i _ => (sf i).ne_zero)]
    simp [deg]
  have hpos : 1 ≤ (∏ i ∈ A, F i).natDegree := by
    rw [he]
    exact Nat.mul_pos (card_pos.mpr (nonempty_iff_ne_empty.mpr ha)) hd
  have hl := Stepanov.bound hsf hpos hp (by rwa [he])
  rw [he, Nat.cast_mul] at hl
  have hc (z : ZMod p) : (∏ i ∈ A, (s * chi ((F i).eval z))) =
      s^A.card * chi ((∏ i ∈ A, F i).eval z) := by
    simp [prod_mul_distrib, chi, eval_prod, map_prod]
  simp_rw [hc]
  rw [← Finset.mul_sum]
  apply le_trans (le_abs_self _)
  rw [abs_mul, abs_pow, hs, one_pow, one_mul]
  exact hl.trans (by linarith)

theorem half_sieve (hl : 20 ≤ ell p) (hp : 10000 * ell p ≤ p.sqrt)
    (F : Fin (ell p) → Pol p) (d : ℕ) (hd : 1 ≤ d) (hdeg : d ≤ 5)
    (deg : ∀ i, (F i).natDegree = d) (sf : ∀ i, Squarefree (F i))
    (cop : Pairwise fun i j => IsCoprime (F i) (F j))
    (s : ℝ) (hs : |s| = 1) (V : Finset (ZMod p))
    (hv : ∀ z ∈ V, ∀ i, chi ((F i).eval z) = s) :
    (V.card : ℝ) ≤ 3 * ell p * Real.sqrt p := by
  let r : Fin (ell p) := ⟨(ell p + 1)/2, by omega⟩
  let I := Iio r
  have hi : I.card = (ell p + 1)/2 := Fin.card_Iio _
  let w (z : ZMod p) (i : Fin (ell p)) := 1 + s * chi ((F i).eval z)
  have nn (z : ZMod p) (i : Fin (ell p)) : 0 ≤ w z i := by
    have hu := chi_abs ((F i).eval z)
    have h : |s * chi ((F i).eval z)| ≤ 1 := by rw [abs_mul, hs, one_mul]; exact hu
    unfold w
    linarith [(abs_le.mp h).1]
  have he : (V.card : ℝ) * 2^I.card ≤
      (p:ℝ) + 2^I.card * (I.card * (d:ℝ) + 6) * Real.sqrt p := by
    calc
      _ = ∑ z ∈ V, ∏ i ∈ I, w z i := by
        have hsq : s*s = 1 := by rw [← pow_two, ← sq_abs, hs, one_pow]
        rw [← nsmul_eq_mul, ← sum_const]
        refine sum_congr rfl fun z hz => ?_
        rw [← prod_const]
        exact prod_congr rfl fun i _ => by unfold w; rw [hv z hz i, hsq]; norm_num
      _ ≤ ∑ z : ZMod p, ∏ i ∈ I, w z i :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => prod_nonneg fun i _ => nn z i)
      _ = ∑ A ∈ I.powerset, ∑ z : ZMod p, ∏ i ∈ A, (s * chi ((F i).eval z)) := by
        unfold w
        simp_rw [prod_one_add]
        rw [sum_comm]
      _ ≤ ∑ A ∈ I.powerset, ((if A = ∅ then (p:ℝ) else 0) +
            (A.card * (2*(d:ℝ)) + 6) * Real.sqrt p) := by
        refine sum_le_sum fun A hA => step_term (by omega) F d hd deg sf cop s hs A ?_
        have h := card_le_card (mem_powerset.mp hA)
        have := Nat.mul_le_mul_left A.card hdeg
        omega
      _ = _ := by
        rw [sum_add_distrib, ← sum_mul, sum_add_distrib, ← sum_mul, total_size]
        simp only [sum_ite_eq', empty_mem_powerset, ite_true, sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        ring
  have hu : (p:ℝ) ≤ 2^I.card * Real.sqrt p := by
    have hsq : Real.sqrt p ≤ 2^I.card := by
      apply (Real.sqrt_le_iff).mpr
      refine ⟨by positivity, ?_⟩
      rw [← pow_mul]
      exact_mod_cast (show p ≤ 2^(I.card*2) from
        (Nat.le_pow_clog (by decide : 1 < 2) p).trans
          (Nat.pow_le_pow_right (by decide) (by change ell p ≤ _; omega)))
    exact (Real.mul_self_sqrt (Nat.cast_nonneg p)).symm.le.trans
      (mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _))
  have h' : (I.card : ℝ) * d + 7 ≤ 3 * ell p := by
    have ht := Nat.mul_le_mul_left I.card hdeg
    exact_mod_cast (show I.card * d + 7 ≤ 3 * ell p by omega)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^I.card)
  linarith [mul_le_mul_of_nonneg_right h'
    (by positivity : 0 ≤ (2:ℝ)^I.card * Real.sqrt p)]

variable {f : Pol p}

private theorem half_misses (hl : 20 ≤ ell p) (hp : 10000 * ell p ≤ p.sqrt)
    (hf : Squarefree f) (hdeg : f.natDegree = 5) {c : Fin (ell p) → ZMod p}
    (hc : greedy f c) : ((misses f c).card : ℝ) ≤ 3 * ell p * Real.sqrt p := by
  let F := fun j => f.comp (C (c j) * X)
  have hD (j) : (F j).natDegree = 5 := by
    rw [show F j = f.comp (C (c j) * X) from rfl, natDegree_comp,
      natDegree_C_mul_of_isUnit (IsUnit.mk0 _ (hc j).1.1), hdeg, natDegree_X, mul_one]
  have hS (j) : Squarefree (F j) := by
    exact sq_comp hf _ (by rw [derivative_C_mul_X]; exact coprime_constant _ _ (hc j).1.1)
  have hC : Pairwise fun i j => IsCoprime (F i) (F j) := by
    intro i j h
    rcases lt_or_gt_of_ne h with h | h
    · exact (hc j).1.2 i h
    · exact ((hc i).1.2 j h).symm
  let V := (misses f c).image (Units.val : (ZMod p)ˣ → ZMod p)
  have he (z) (hz : z ∈ V) (i : Fin (ell p)) :
      chi ((F i).eval z) = -1 := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    exact chi_nonsquare (by simpa [F,eval_comp] using (mem_filter.mp hu).2 i)
  simpa only [V,card_image_of_injective _ Units.val_injective] using
    half_sieve hl hp F 5 (by decide) le_rfl hD hS hC (-1) (by norm_num) V he

private theorem half_positives (h : 20 ≤ ell p) (hp : 10000 * ell p ≤ p.sqrt)
    (hl : ell p < p) :
    ((positives p).card : ℝ) ≤ 3 * ell p * Real.sqrt p := by
  let F := fun j : Fin (ell p) => (X + C (j.val : ZMod p))
  have hC : Pairwise fun i j => IsCoprime (F i) (F j) := by
    intro i j hij
    rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed (ZMod p) (AlgebraicClosure (ZMod p))]
    intro x
    simp only [F, map_add, aeval_X, aeval_C]
    by_contra! h
    have e := (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
      (add_left_cancel (h.1.trans h.2.symm))
    have ev := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt (i.isLt.trans hl), ZMod.val_natCast_of_lt (j.isLt.trans hl)] at ev
    exact hij (Fin.ext ev)
  have he (z) (hz : z ∈ positives p) (i : Fin (ell p)) :
      chi ((F i).eval z) = 1 := by simpa [F] using (mem_filter.mp hz).2 i
  exact half_sieve h hp F 1 le_rfl (by decide) (fun _ => natDegree_X_add_C _)
    (fun _ => (separable_X_add_C _).squarefree) hC 1 (by norm_num) (positives p) he

private theorem half_roots (hp : p ≠ 2) (hs : 40 ≤ p.sqrt) (hf : Squarefree f)
    (hdeg : f.natDegree = 5) (h0 : ∀ x : ZMod p, f.eval x ≠ 0) :
    (p : ℝ) - 30 * Real.sqrt p ≤ 2 * (rootsAbove f).card := by
  have he : (f.comp (X^2)).natDegree = 10 := by rw [natDegree_comp,hdeg]; simp
  have h := Stepanov.bound (sq_double hp hf (h0 0)) (by omega) (by omega) (by omega)
  rw [he] at h
  have hx (x : ZMod p) : chi ((f.comp (X^2)).eval x) =
      2 * (if IsSquare (f.eval (x^2)) then (1:ℝ) else 0) - 1 := by
    rw [eval_comp, eval_pow, eval_X]
    by_cases hs : IsSquare (f.eval (x^2))
    · rw [chi_square (h0 _) hs, ite_eq_left hs]; norm_num
    · rw [chi_nonsquare hs, ite_eq_right hs]; norm_num
  have hlo := (abs_le.mp h).1
  simp_rw [hx] at hlo
  rw [sum_sub_distrib, ← mul_sum, sum_boole (fun x : ZMod p => IsSquare (f.eval (x^2))),
    sum_const, card_univ, ZMod.card, nsmul_eq_mul] at hlo
  unfold rootsAbove
  norm_num at hlo
  linarith [Real.sqrt_nonneg (p:ℝ)]

end Character

open Character in
/-- The character estimates required for algebraic recovery, without
an external Weil bound. -/
theorem character_estimates : CharacterEstimates := by
  intro b _
  filter_upwards [large_cutoff, eventually_gt_atTop (2^19)] with p hlarge hp
  intro inst a J hg
  have hn : 20 ≤ ell p := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hp
  have hs : 10000 * ell p ≤ p.sqrt := by
    apply Nat.le_sqrt.mpr
    rw [← sq]
    have hc : ell p ≤ ell p ^ 2 := by nlinarith
    calc
      _ ≤ (10000 * ell p ^ 2)^2 := by gcongr
      _ = 100 * (1000 * ell p^2)^2 := by ring
      _ ≤ p := hlarge.le
  let f := quintic a
  let h := Units.mk0 (f.eval 0) (hg.2.1 0)
  have hl : 25 * ell p < p := by have := Nat.sqrt_le_self p; omega
  obtain ⟨c,hc⟩ := greedy_exists (quintic_degree a) (hg.2.1 0) hl
  refine ⟨h,c,rfl,hc,half_misses hn hs hg.1 (quintic_degree a) hc,?_⟩
  apply prelim_enough h (by exact_mod_cast (show 1 ≤ ell p by omega)) (large_sqrt hlarge)
  · exact half_positives hn hs (by omega)
  · exact half_roots (by omega) (by omega) hg.1 (quintic_degree a) hg.2.1

#print axioms character_estimates
end CDHDLog
