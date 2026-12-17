import TrialDivision

/-! Enumerate the primes up to a public polynomial bound. The prime
test is a reusable conditional that preserves the tested register. -/
noncomputable section
namespace CDHDLog.Machine.Public.Bits.Regs
open Finset

def twoWord := ((write 0 true).seq (write 0 false)).seq (push 0 3)

theorem twoWord_ok (r : File) :
    BitEffect twoWord (atRest r) (atRest ((2:ℕ).bits::r)) 10 := by
  have h₁ := write_ok 0 true (words [] [] [] (encode r))
  have h₂ := write_ok 0 false (words [true] [] [] (encode r))
  rw [set0] at h₁ h₂
  exact (h₁.seq h₂).seq (write0 [false,true] [] [] r)

def ifPrime (yes no : Fragment) := (countDivisors.seq twoWord).seq (conditional yes no)

theorem ifPrime_ok {yes no : Fragment} {y : Stacks} {t : ℕ} (n : ℕ) (r : File)
    (h : BitEffect (if n.Prime then yes else no) (atRest (n.bits::r)) y t) :
    BitEffect (ifPrime yes no) (atRest (n.bits::r)) y (2800*(n+1)^3+t) := by
  have hc : BitEffect (if 2 = tally n 0 then yes else no) (atRest (n.bits::r)) y t := by
    simpa only [eq_comm (a := 2),tally_prime] using h
  have hh := ((countDivisors_ok n r).seq (twoWord_ok _)).seq
    (conditional_ok 2 (tally n 0) _ hc)
  apply hh.mono
  rw [show (2:ℕ).bits.length = 2 by decide]
  nlinarith [length_bits (tally n 0),tally_bound n 0,Nat.zero_le (n^3)]

def primeTail (n i : ℕ) :=
  ∏ q ∈ (range (n+1)).filter (fun q => q.Prime ∧ i < q), q

theorem primeTail_start (n : ℕ) : primeTail n n = 1 := by
  unfold primeTail
  apply prod_eq_one
  intro q hq
  obtain ⟨hq,_,hh⟩ := mem_filter.mp hq
  rw [mem_range] at hq
  omega

theorem primeTail_end (p : ℕ) :
    primeTail (ell p ^ 4) 0 = ∏ q ∈ smallPrimes p, q := by
  unfold primeTail smallPrimes
  have h (q : ℕ) : (q.Prime ∧ 0 < q) ↔ q.Prime := and_iff_left_of_imp Nat.Prime.pos
  simp_rw [h]

theorem primeTail_step {n i : ℕ} (hi : i < n) :
    primeTail n i = if (i+1).Prime then (i+1)*primeTail n (i+1) else primeTail n (i+1) := by
  unfold primeTail
  let S := (range (n+1)).filter (fun q => q.Prime ∧ i+1 < q)
  split_ifs with h
  · have hh : (range (n+1)).filter (fun q => q.Prime ∧ i < q) = insert (i+1) S := by
      ext q
      simp only [mem_insert,S,mem_filter,mem_range]
      by_cases hq : q = i+1
      · subst q; simp [h,hi]
      · simp only [hq,false_or,show i < q ↔ i+1 < q by omega]
    rw [hh,prod_insert (by simp [S])]
  · have hh : (range (n+1)).filter (fun q => q.Prime ∧ i < q) = S := by
      ext q
      simp only [S,mem_filter,mem_range]
      by_cases hq : q = i+1
      · subst q; simp [h]
      · simp only [show i < q ↔ i+1 < q by omega]
    rw [hh]

theorem primeTail_length (n i : ℕ) : (primeTail n i).bits.length ≤ (n+1)^2 := by
  have hh (S : Finset ℕ) (hs : S ⊆ range (n+1)) :
      (∏ x ∈ S, x).bits.length ≤ S.card*n+1 := by
    induction S using Finset.induction_on with
    | empty => simp only [prod_empty,card_empty,zero_mul,zero_add]; decide
    | @insert x S hx ih =>
      have hx' := mem_range.mp (hs (mem_insert_self _ _))
      have ht := ih ((subset_insert x S).trans hs)
      rw [prod_insert hx,card_insert_of_notMem hx,Nat.succ_mul]
      exact (mul_length _ _).trans (by have := length_bits x; omega)
  unfold primeTail
  apply (hh _ (filter_subset _ _)).trans
  have h := card_filter_le (range (n+1)) (fun q => q.Prime ∧ i < q)
  rw [card_range] at h
  nlinarith

def multiplyNext := (((exchange.seq (pick 1)).seq multiply).seq exchange)

theorem multiplyNext_ok (q z : ℕ) (r : File) :
    BitEffect multiplyNext (atRest (q.bits::z.bits::r)) (atRest (q.bits::(q*z).bits::r))
      (1400*(q.bits.length+z.bits.length+1)^2) := by
  have h₁ := exchange_ok q.bits z.bits r
  have h₂ := pick_ok [z.bits] q.bits r
  have h₃ := multiply_ok q z (q.bits::r)
  have h₄ := exchange_ok (q*z).bits q.bits r
  have hh := ((h₁.seq h₂).seq h₃).seq h₄
  simp only [load] at hh
  apply hh.mono
  nlinarith [mul_length q z,Nat.zero_le (q.bits.length*z.bits.length)]

def primeStep := ifPrime multiplyNext (pass 0)

theorem primeStep_ok {i n : ℕ} (hi : i < n) (r : File) :
    BitEffect primeStep (atRest ((i+1).bits::(primeTail n (i+1)).bits::r))
      (atRest ((i+1).bits::(primeTail n i).bits::r)) (9000*(n+1)^4) := by
  let z := primeTail n (i+1)
  have hb : (i+1).bits.length+z.bits.length+1 ≤ 2*(n+1)^2 := by
    unfold z
    nlinarith [length_bits (i+1),primeTail_length n (i+1)]
  have he : BitEffect (if (i+1).Prime then multiplyNext else pass 0)
      (atRest ((i+1).bits::z.bits::r))
      (atRest ((i+1).bits::(primeTail n i).bits::r)) (5600*(n+1)^4) := by
    rw [primeTail_step hi]
    split_ifs
    · exact (multiplyNext_ok _ _ _).mono (by nlinarith [Nat.pow_le_pow_left hb 2])
    · exact (pass_ok _ _).mono (by have : 1 ≤ (n+1)^4 := Nat.one_le_pow _ _ (by omega); omega)
  apply (ifPrime_ok (i+1) _ he).mono
  have h := Nat.pow_le_pow_left (by omega : i+1+1 ≤ n+1) 3
  nlinarith [Nat.pow_le_pow_right (by omega : 0 < n+1) (show 3 ≤ 4 by decide)]

def primorial := insertOne.seq (countdown primeStep)

theorem primorial_ok (n : ℕ) (r : File) :
    BitEffect primorial (atRest (n.bits::r)) (atRest ((primeTail n 0).bits::r))
      (9300*(n+1)^5) := by
  have hl := countdown_ok (fun i => (primeTail n i).bits::r) n (9000*(n+1)^4)
    (fun _ hi => primeStep_ok hi r)
  rw [primeTail_start] at hl
  apply ((insert_one n.bits r).seq hl).mono
  nlinarith [length_bits n,Nat.zero_le (n^3),Nat.zero_le (n^4),Nat.zero_le (n^5)]

#print axioms primorial_ok
end CDHDLog.Machine.Public.Bits.Regs
