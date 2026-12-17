import DivStep

/-! Binary quotient for arbitrary positive divisors. The running pair
contains both the true remainder and the true quotient of the prefix. -/
noncomputable section
namespace CDHDLog.Machine.Public.Bits.Regs

theorem bit_quot (v : Bool) (x p : ℕ) (hp : 0 < p) :
    Nat.bit v x / p = Nat.bit (decide (p ≤ Nat.bit v (x%p))) (x/p) := by
  have he : Nat.bit v x = p * (2 * (x/p)) + Nat.bit v (x%p) := by
    rw [Nat.bit_val,Nat.bit_val]
    linear_combination 2 * (Nat.mod_add_div x p).symm
  have hn : Nat.bit v (x%p) < 2*p := by
    have := Nat.mod_lt x hp
    rw [Nat.bit_val]; cases v <;> simp <;> omega
  rw [he,Nat.mul_add_div hp,Nat.bit_val _ (x/p)]
  by_cases h : p ≤ Nat.bit v (x%p)
  · rw [decide_eq_true h,Bool.toNat_true,Nat.div_eq_of_lt_le (by simpa using h :
      1*p ≤ Nat.bit v (x%p)) hn]
  · rw [decide_eq_false h,Bool.toNat_false,Nat.div_eq_of_lt (by omega : Nat.bit v (x%p) < p)]

def quotientBody (v : Bool) := (digitAt 1 v).seq divStep

theorem quotientBody_ok (v : Bool) (x p : ℕ) (hp : 0 < p) (a : Word) (r : File) :
    BitEffect (quotientBody v) (atRest (a::(x%p).bits::(x/p).bits::p.bits::r))
      (atRest (a::(Nat.bit v x%p).bits::(Nat.bit v x/p).bits::p.bits::r))
      (550*(a.length+x.bits.length+p.bits.length+1)) := by
  have hn : Nat.bit v (x%p) < 2*p := by
    have := Nat.mod_lt x hp
    rw [Nat.bit_val]; cases v <;> simp <;> omega
  have ht := (digitAt_ok [a] (x%p) v ((x/p).bits::p.bits::r)).seq
    (divStep_ok a _ (x/p) p hn r)
  have he : Nat.bit v x % p = Nat.bit v (x%p) % p := by
    rw [Nat.bit_val,Nat.bit_val]
    simp [Nat.add_mod,Nat.mul_mod]
  rw [he,bit_quot v x p hp]
  simp only [load] at ht
  have hr := bits_mono (Nat.mod_lt x hp).le
  have hz := bits_mono (Nat.div_le_self x p)
  have hh := bit_length v (x%p)
  exact ht.mono (by omega)

def divide := (insertAcc.seq insertAcc).seq (fold quotientBody)

theorem divide_ok (n p : ℕ) (hp : 0 < p) (r : File) :
    BitEffect divide (atRest (n.bits::p.bits::r)) (atRest ((n%p).bits::(n/p).bits::p.bits::r))
      (580*(n.bits.length+p.bits.length+1)^2) := by
  let R := fun x : ℕ => (x%p).bits::(x/p).bits::p.bits::r
  let ok := fun k x : ℕ => k+x.bits.length ≤ n.bits.length
  let C := 550*(n.bits.length+p.bits.length+1)
  have iteration (v : Bool) (x : ℕ) (tail : Word) (h : ok (tail.length+1) x) :
      ok tail.length (Nat.bit v x) ∧
      BitEffect (quotientBody v) (atRest (tail :: R x)) (atRest (tail :: R (Nat.bit v x))) C := by
    unfold ok at h ⊢
    exact ⟨by have := bit_length v x; omega,
      (quotientBody_ok v x p hp tail r).mono (by unfold C; omega)⟩
  have ht := fold_ok R (fun x v => Nat.bit v x) ok iteration n.bits.reverse 0 (by simp [ok])
  unfold C R at ht
  rw [List.reverse_reverse,List.length_reverse,binary_fold,Nat.zero_mod,Nat.zero_div] at ht
  apply (((insertAcc_ok n.bits (p.bits::r)).seq (insertAcc_ok n.bits ([]::p.bits::r))).seq ht).mono
  nlinarith [Nat.zero_le (n.bits.length*p.bits.length),Nat.zero_le (p.bits.length^2)]

def quotient := divide.seq erase

theorem quotient_ok (n p : ℕ) (hp : 0 < p) (r : File) :
    BitEffect quotient (atRest (n.bits::p.bits::r)) (atRest ((n/p).bits::p.bits::r))
      (600*(n.bits.length+p.bits.length+1)^2) := by
  apply ((divide_ok n p hp r).seq (erase_ok (n%p).bits [] [] ((n/p).bits::p.bits::r))).mono
  nlinarith [bits_mono (Nat.mod_lt n hp).le,Nat.zero_le (n.bits.length*p.bits.length)]

#print axioms quotient_ok
end CDHDLog.Machine.Public.Bits.Regs
