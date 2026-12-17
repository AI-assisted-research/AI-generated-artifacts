import CantorLoop

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5.2. The public order discovery step uses all primes through ℓ⁴, but
only the primes dividing the order need hidden scalar multiplications.
-/
noncomputable section
namespace CDHDLog
open Finset Machine.CantorCode
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {f : Pol p} {b : ℝ}

/-- The product made from the generator tests equals the group order. -/
theorem order_found (J : Jacobian f) (hg : goodCurve b f J) (B : Reduced f)
    (hB : generates J B) :
    let := J.law
    let T := discover B (smallPrimes p)
    T = (cardJ J).primeFactors ∧ ∏ q ∈ T, q = cardJ J := by
  let := J.law
  let := J.finite
  have ho : addOrderOf B = cardJ J := by
    have hz : ∀ a, a ∈ AddSubgroup.zmultiples B := by
      intro a
      obtain ⟨d,rfl⟩ := hB a
      exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples B) d
    rw [addOrderOf_eq_card_of_forall_mem_zmultiples hz,Nat.card_eq_fintype_card]
    rfl
  have hs := hg.2.2.2.2.1
  have hm := discover_correct B (smallPrimes p) smallPrimes_prime (by rwa [ho])
    (by rw [ho]; exact prime_cover J hg)
  rw [ho] at hm
  dsimp only
  rw [hm,Nat.prod_primeFactors_of_squarefree hs]
  exact ⟨rfl,rfl⟩

theorem order_bound (J : Jacobian f) (hg : goodCurve b f J) :
    cardJ J < 2 ^ (2*ell p + 1) := by
  have hp := (Fact.out : p.Prime).one_lt
  have hp' : (1:ℝ) < p := by exact_mod_cast hp
  have hs : ((p : ℝ)^2)^(3/4 : ℝ) ≤ (p : ℝ)^2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (x := (p : ℝ)^2)
      (by nlinarith) (show (3:ℝ)/4 ≤ 1 by norm_num)
  have hu : (cardJ J : ℝ) < 2 * (p:ℝ)^2 := by nlinarith [hg.2.2.2.2.2.1.2]
  have hu' : cardJ J < 2 * p^2 := by exact_mod_cast hu
  rw [pow_succ',Nat.mul_comm 2 (ell p),pow_mul]
  exact hu'.trans_le (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) p) 2))

theorem bit_sum (J : Jacobian f) (hg : goodCurve b f J) :
    let N := cardJ J
    ∑ q ∈ N.primeFactors, (N/q).bits.length ≤ (2*ell p+1)^2 := by
  let N := cardJ J
  have hu : N < 2 ^ (2*ell p+1) := order_bound J hg
  have hl : 2^N.primeFactors.card ≤ N := by
    calc
      _ = ∏ _q ∈ N.primeFactors, 2 := by simp
      _ ≤ ∏ q ∈ N.primeFactors, q := prod_le_prod fun q hq => (Nat.mem_primeFactors.mp hq).1.two_le
      _ = N := Nat.prod_primeFactors_of_squarefree hg.2.2.2.2.1
  have hc := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hl.trans hu.le)
  calc
    _ ≤ ∑ _q ∈ N.primeFactors, (2*ell p+1) := by
      apply sum_le_sum
      intro q _
      rw [Nat.size_eq_bits_len,Nat.size_le]
      exact (Nat.div_le_self N q).trans_lt hu
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul,sq]
      exact Nat.mul_le_mul_right _ hc

/-- Sum of the certified query bounds in projection_machine, once per
discovered factor. No hidden arithmetic is charged to the public scan. -/
theorem projection_budget (J : Jacobian f) (hg : goodCurve b f J) (B : Reduced f)
    (hB : generates J B) :
    let := J.law
    let T := discover B (smallPrimes p)
    let N := ∏ q ∈ T, q
    ∑ q ∈ T, (N/q).bits.length * (digitBound*ell p) ≤ 9 * digitBound * ell p^3 := by
  obtain ⟨ht,hn⟩ := order_found J hg B hB
  have hl : 0 < ell p := Nat.clog_pos (by decide) (Fact.out : p.Prime).one_lt
  dsimp only
  rw [hn,ht,← sum_mul]
  calc
    _ ≤ (2*ell p+1)^2 * (digitBound*ell p) :=
      Nat.mul_le_mul_right _ (bit_sum J hg)
    _ ≤ (3*ell p)^2 * (digitBound*ell p) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by ring

#print axioms projection_budget
end CDHDLog
