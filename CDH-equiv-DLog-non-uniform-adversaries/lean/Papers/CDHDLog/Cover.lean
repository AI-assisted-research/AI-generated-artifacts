import Geometry

/-! Prime-index subgroup cover for Lemma 5, p. 5. -/
noncomputable section
namespace CDHDLog
open Filter Finset
open scoped Classical

private theorem factor_bound {n p : ℕ} (h : Squarefree n) (hp : 8 ≤ p)
    (hi : (n : ℝ) ∈ interval ((p : ℝ)^2)) :
    1 < n ∧ (n : ℝ) ≤ 2 * (p : ℝ)^2 ∧
    (n.primeFactors.card : ℝ) ≤ 4 * Real.log p := by
  have hp' : (8:ℝ) ≤ p := by exact_mod_cast hp
  have hs : ((p : ℝ)^2)^(3/4 : ℝ) ≤ (p : ℝ)^2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (x := (p : ℝ)^2)
      (by nlinarith) (show (3:ℝ)/4 ≤ 1 by norm_num)
  have hlo := hi.1
  have hhi := hi.2
  have hn : (1:ℝ) < n := by nlinarith
  have hu : (n:ℝ) ≤ 2 * (p:ℝ)^2 := by linarith
  refine ⟨by exact_mod_cast hn,hu,?_⟩
  have hl : 2^n.primeFactors.card ≤ n := by
    calc
      _ = ∏ _q ∈ n.primeFactors, 2 := by simp
      _ ≤ ∏ q ∈ n.primeFactors, q := prod_le_prod fun q hq => (Nat.mem_primeFactors.mp hq).1.two_le
      _ = n := Nat.prod_primeFactors_of_squarefree h
  have hlog := Real.log_le_log (by positivity : 0 < (2:ℝ)^n.primeFactors.card)
    ((show (2:ℝ)^n.primeFactors.card ≤ n by exact_mod_cast hl).trans hu)
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog
  have hlp := Real.log_le_log (by norm_num : (0:ℝ)<2^3) (by norm_num; exact hp : (2:ℝ)^3 ≤ p)
  rw [Real.log_pow] at hlp
  norm_num at hlp hlog
  nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) n.primeFactors.card]

theorem cover_exists {p : ℕ} [Fact p.Prime] {f : Pol p} {b : ℝ} (_hb : 0 < b)
    (J : Jacobian f) (hg : goodCurve b f J) (hp : 8 ≤ p) : subgroupCover J b := by
  let := J.law
  let := J.finite
  obtain ⟨_,_,⟨B,hB⟩,_,hs,hi,hq⟩ := hg
  obtain ⟨hn,hsize,hcount⟩ := factor_bound hs hp hi
  have ho : addOrderOf B = cardJ J := by
    have hz : ∀ a, a ∈ AddSubgroup.zmultiples B := by
      intro a
      obtain ⟨d,rfl⟩ := hB a
      exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples B) d
    rw [addOrderOf_eq_card_of_forall_mem_zmultiples hz, Nat.card_eq_fintype_card]
    rfl
  let H := fun q : ℕ => AddSubgroup.zmultiples (q • B)
  let S := fun q => (exceptions J).toFinset.filter (fun t => pointClass J t ∈ H q)
  refine ⟨(cardJ J).primeFactors,H,S,pointClass J,hcount,?_,?_⟩
  · intro t ht
    obtain ⟨d,hd⟩ := hB (pointClass J t)
    have ht' : t ∈ exceptions J := Set.mem_toFinset.mp ht
    have ng : ¬ (d.gcd (cardJ J) = 1) := by
      intro e
      obtain ⟨m,_,hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime
        (Nat.coprime_iff_gcd_eq_one.mpr e) hn
      have hgen : generates J (pointClass J t) := by
        have hrec : m • pointClass J t = B := by
          rw [← hd, ← mul_smul, mul_comm, ← mod_addOrderOf_nsmul, ho, hm, one_smul]
        intro y
        obtain ⟨j,hj⟩ := hB y
        exact ⟨j*m, by rw [mul_smul, hrec, hj]⟩
      exact ht'.2 ⟨pointClass J t,by simp [pointClass, ht'.1, affine],
        by simp [pointClass, ht'.1, affine],hgen⟩
    obtain ⟨q,hprime,hdiv⟩ := Nat.exists_prime_and_dvd ng
    have hqn := hdiv.trans (Nat.gcd_dvd_right d (cardJ J))
    refine mem_biUnion.mpr ⟨q,Nat.mem_primeFactors.mpr ⟨hprime,hqn,by omega⟩,
      mem_filter.mpr ⟨ht,?_⟩⟩
    obtain ⟨j,hj⟩ := hdiv.trans (Nat.gcd_dvd_left d (cardJ J))
    rw [← hd, hj, mul_comm, mul_smul]
    exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) _
  · intro q hmem
    obtain ⟨hprime,hdiv,_⟩ := Nat.mem_primeFactors.mp hmem
    refine ⟨class_unique J (S q) (fun t ht =>
      (show t ∈ exceptions J from Set.mem_toFinset.mp (mem_filter.mp ht).1).1),
      fun t ht => (mem_filter.mp ht).2,?_⟩
    have hcard : q * Nat.card (H q) = cardJ J := by
      unfold H
      rw [Nat.card_zmultiples, addOrderOf_nsmul_of_dvd hprime.ne_zero (ho.symm ▸ hdiv),
        ho, Nat.mul_div_cancel' hdiv]
    refine le_trans (mul_le_mul_of_nonneg_right (hq q hprime hdiv).1 (Nat.cast_nonneg _)) ?_
    rw [← Nat.cast_mul, hcard]
    exact hsize

theorem lemma5 : Lemma5 := by
  apply lemma5_of_cover
  intro b hb
  filter_upwards [eventually_ge_atTop 8] with p hp
  intro inst a J hg
  exact cover_exists hb J hg hp

#print axioms lemma5
end CDHDLog
