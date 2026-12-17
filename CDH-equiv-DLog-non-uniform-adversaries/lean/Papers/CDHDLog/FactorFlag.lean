import CRT

/-! Test whether the current countdown register is a prime factor of N.
The two running CRT registers and N are preserved. -/
noncomputable section
namespace CDHDLog.Machine.Public.Bits.Regs

def dividesN := (((((pick 0).seq (pick 4)).seq reduce).seq under).seq
  (write 3 false)).seq (conditional (write 0 true) (write 0 false))

def flagged (b : Bool) (u : File) := words [b] [] [] (encode u)

theorem mark_ok (b : Bool) (u : File) :
    BitEffect (write 0 b) (atRest u) (flagged b u) 1 := by
  have hw := write_ok 0 b (words [] [] [] (encode u))
  rw [set0] at hw
  exact hw

theorem dividesN_ok (q z L N : ℕ) (u : File) (hq : 0 < q) (hz : z < L) (hl : L ≤ N) :
    BitEffect dividesN (atRest (q.bits::z.bits::L.bits::N.bits::u))
      (flagged (decide (q ∣ N)) (q.bits::z.bits::L.bits::N.bits::u))
      (800*(q.bits.length+N.bits.length+1)^2) := by
  let v := q.bits::z.bits::L.bits::N.bits::u
  have hh := (((pick_ok [] q.bits (z.bits::L.bits::N.bits::u)).seq
    (pick_ok [q.bits,q.bits,z.bits,L.bits] N.bits u)).seq (reduce_ok N q hq v)).seq
    (under_ok (N%q).bits q.bits v)
  have hw := write_ok 3 false (words [] [] [] (encode ((N%q).bits::v)))
  rw [set3] at hw
  have he : BitEffect (if 0=N%q then write 0 true else write 0 false)
      (atRest v) (flagged (decide (q ∣ N)) v) 1 := by
    rw [decide_eq_decide.mpr (show q ∣ N ↔ 0=N%q by rw [Nat.dvd_iff_mod_eq_zero,eq_comm])]
    split_ifs with h
    · rw [decide_eq_true h]; exact mark_ok _ _
    · rw [decide_eq_false h]; exact mark_ok _ _
  have ht := (hh.seq hw).seq (conditional_ok 0 (N%q) v he)
  simp only [load,show (0:ℕ).bits.length = 0 by decide] at ht
  apply ht.mono
  have := bits_mono hz.le
  have := bits_mono hl
  have := bits_mono (Nat.mod_lt N hq).le
  nlinarith

def factorFlag := ifPrime dividesN (write 0 false)

theorem factorFlag_ok (q z L N K : ℕ) (u : File) (hq : 0 < q) (hz : z < L)
    (hl : L ≤ N) (hk : q+1 ≤ K) (hn : N.bits.length ≤ K) :
    BitEffect factorFlag (atRest (q.bits::z.bits::L.bits::N.bits::u))
      (flagged (decide (q ∈ N.primeFactors)) (q.bits::z.bits::L.bits::N.bits::u))
      (7000*K^3) := by
  have he : BitEffect (if q.Prime then dividesN else write 0 false)
      (atRest (q.bits::z.bits::L.bits::N.bits::u))
      (flagged (decide (q ∈ N.primeFactors)) (q.bits::z.bits::L.bits::N.bits::u))
      (800*(q.bits.length+N.bits.length+1)^2) := by
    split_ifs with h
    · rw [decide_eq_decide.mpr (show q ∈ N.primeFactors ↔ q ∣ N by simp [Nat.mem_primeFactors,h,show N≠0 by omega])]
      exact dividesN_ok q z L N u hq hz hl
    · rw [decide_eq_false (show q ∉ N.primeFactors by simp [Nat.mem_primeFactors,h])]
      exact (mark_ok false _).mono (by have := Nat.one_le_pow 2 (q.bits.length+N.bits.length+1) (by omega); omega)
  apply (ifPrime_ok q _ he).mono
  have := Nat.pow_le_pow_left hk 3
  have := Nat.pow_le_pow_left (show q.bits.length+N.bits.length+1 ≤ 2*K by
    have := length_bits q; omega) 2
  have := Nat.pow_le_pow_right (show 0<K by omega) (show 2≤3 by decide)
  nlinarith

#print axioms factorFlag_ok
end CDHDLog.Machine.Public.Bits.Regs
