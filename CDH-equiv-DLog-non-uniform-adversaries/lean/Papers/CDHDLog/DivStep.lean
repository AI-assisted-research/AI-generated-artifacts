import Modulo

/-! A long-division step for the public binary register file.
When the partial remainder is large enough, subtract and write one.
Otherwise retain it and write zero. -/
noncomputable section
namespace CDHDLog.Machine.Public.Bits.Regs

def digitAt (k : ℕ) (v : Bool) := ((pick k).seq (digit v)).seq (replace k)

theorem digitAt_ok (u : File) (x : ℕ) (v : Bool) (r : File) :
    BitEffect (digitAt u.length v) (atRest (u++x.bits::r))
      (atRest (u++(Nat.bit v x).bits::r)) (4*load u+30*x.bits.length+42) := by
  have ht := ((pick_ok u x.bits r).seq (digit_ok v x (u++x.bits::r))).seq
    (replace_ok u x.bits (Nat.bit v x).bits r)
  exact ht.mono (by have := bit_length v x; omega)

def emitBit := dispatch 2 fun c =>
  if c.getD false then ((push 1 3).seq (replace 1)).seq (digitAt 2 true)
  else digitAt 2 false

theorem emitBit_ok (a : Word) (x z p : ℕ) (hx : x < 2*p) (r : File) :
    BitEffect emitBit (words [] (x-p).bits [decide (p ≤ x)] (encode (a::x.bits::z.bits::p.bits::r)))
      (atRest (a::(x%p).bits::(Nat.bit (decide (p ≤ x)) z).bits::p.bits::r))
      (1+110*(a.length+x.bits.length+z.bits.length+1)) := by
  apply dispatch_cons (b:=decide (p ≤ x)) (l:=[]) rfl
  rw [set2]
  by_cases hp : p ≤ x
  · have he : x%p = x-p := by
      rw [Nat.mod_eq_sub_mod hp,Nat.mod_eq_of_lt (by omega)]
    rw [he,decide_eq_true hp]
    have ht := ((write1 (x-p).bits [] [] (a::x.bits::z.bits::p.bits::r)).seq
      (replace_ok [a] x.bits (x-p).bits (z.bits::p.bits::r))).seq
      (digitAt_ok [a,(x-p).bits] z true (p.bits::r))
    simp only [load] at ht
    exact ht.mono (by have := bits_mono (Nat.sub_le x p); omega)
  · rw [decide_eq_false hp,Nat.mod_eq_of_lt (by omega : x < p),Nat.sub_eq_zero_of_le (by omega : x ≤ p)]
    have ht := digitAt_ok [a,x.bits] z false (p.bits::r)
    simp only [load] at ht
    exact ht.mono (by omega)

def divStep :=
  (((((pick 3).seq (pick 2)).seq (pop 3 1)).seq (pop 3 0)).seq sub).seq emitBit

theorem divStep_ok (a : Word) (x z p : ℕ) (hx : x < 2*p) (r : File) :
    BitEffect divStep (atRest (a::x.bits::z.bits::p.bits::r))
      (atRest (a::(x%p).bits::(Nat.bit (decide (p ≤ x)) z).bits::p.bits::r))
      (240*(a.length+x.bits.length+z.bits.length+p.bits.length+1)) := by
  have h₁ := pick_ok [a,x.bits,z.bits] p.bits r
  have h₂ := pick_ok [p.bits,a] x.bits (z.bits::p.bits::r)
  have ht := ((((h₁.seq h₂).seq (read1 x.bits [] [] _)).seq (read0 p.bits x.bits [] _)).seq
    (sub_ok p x (encode (a::x.bits::z.bits::p.bits::r)))).seq (emitBit_ok a x z p hx r)
  simp only [load] at ht
  exact ht.mono (by omega)

#print axioms divStep_ok
end CDHDLog.Machine.Public.Bits.Regs
