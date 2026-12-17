import TrialStream

/-! Generate a public nonzero multiplier for a given pair of positive
countdown registers. No multiplier stream is supplied as advice. -/
noncomputable section
namespace CDHDLog.Machine.Public.Explicit
open Bits Bits.Regs

def trialSize (p : ℕ) := innerCount p + outerCount p + ell p + 1

variable {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (a : Fin 4 → ZMod p)

def loopWords (i j : ℕ) (z : ZMod p) (u : File) :=
  i.bits::j.bits::word z::(innerCount p).bits::(params a ++ u)

def trialPower := ((((pick 4).seq (pick 7)).seq (pick 2)).seq decrement).seq power

include hp in
theorem trialPower_ok {i j : ℕ} (hi : i < innerCount p) (hj : j < outerCount p)
    (z : ZMod p) (u : File) :
    BitEffect trialPower (atRest (loopWords a (i+1) (j+1) z u))
      (atRest (word ((a 0)^i)::p.bits::loopWords a (i+1) (j+1) z u))
      (900000*(trialSize p)^3) := by
  let v := loopWords a (i+1) (j+1) z u
  let w := word (a 1)::word (a 2)::word (a 3)::word (twist a)::(RootCode.schedule p).reverse::u
  let s := [(i+1).bits,(j+1).bits,word z,(innerCount p).bits]
  have h₁ := pick_ok s p.bits ((ell p).bits::word (a 0)::w)
  have h₂ := pick_ok (p.bits::(s++[p.bits,(ell p).bits])) (word (a 0)) w
  have h₃ := pick_ok [word (a 0),p.bits] (i+1).bits
    ((j+1).bits::word z::(innerCount p).bits::(params a ++ u))
  have h₄ := power_ok i (a 0).val p (Fact.out : p.Prime).one_lt (a 0).val_lt v
  have hv : ((a 0)^i).val = (a 0).val^i%p := by
    rw [← ZMod.val_natCast,Nat.cast_pow,ZMod.natCast_zmod_val]
  rw [← hv] at h₄
  have he := (((h₁.seq h₂).seq h₃).seq (predecessor_ok (i+1) _)).seq h₄
  simp only [s,load,List.cons_append,List.nil_append] at he
  apply he.mono
  have := length_bits i
  have := length_bits (i+1)
  have := length_bits (j+1)
  have := length_bits (innerCount p)
  have := length_bits (ell p)
  have := word_bound (a 0)
  have := word_bound z
  have := order_length hp
  have hK : innerCount p + outerCount p + ell p + 1 = trialSize p := rfl
  have hh : (i.bits.length+p.bits.length+1)^3 ≤ (trialSize p)^3 :=
    Nat.pow_le_pow_left (by omega) _
  have : trialSize p ≤ (trialSize p)^3 := Nat.le_self_pow (by decide) _
  omega

def trialMultiplier := (((trialPower.seq (pick 3)).seq multiply).seq reduce).seq under

include hp in
theorem trialMultiplier_ok (hP : outerCount p < p)
    {i j : ℕ} (hi : i < innerCount p) (hj : j < outerCount p) (z : ZMod p) (u : File) :
    BitEffect trialMultiplier (atRest (loopWords a (i+1) (j+1) z u))
      (atRest (trialWords a (multiplier a j i) (i+1) (j+1) z u)) (930000*(trialSize p)^3) := by
  let v := loopWords a (i+1) (j+1) z u
  let t := (a 0)^i
  have h₁ := pick_ok [word t,p.bits,(i+1).bits] (j+1).bits
    (word z::(innerCount p).bits::(params a ++ u))
  have he := ((((trialPower_ok hp a hi hj z u).seq h₁).seq (multiply_ok (j+1) t.val _)).seq
    (reduce_ok ((j+1)*t.val) p (Fact.out : p.Prime).pos v)).seq
    (under_ok (((j+1)*t.val)%p).bits p.bits v)
  have hv : (multiplier a j i).val = ((j+1)*t.val)%p := by
    rw [multiplier,ZMod.val_mul,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : j+1 < p)]
  unfold trialWords
  rw [word,hv]
  simp only [load] at he
  apply he.mono
  have := length_bits (i+1)
  have := length_bits (j+1)
  have := bits_mono t.val_lt.le
  have := bits_mono (Nat.mod_lt ((j+1)*t.val) (Fact.out : p.Prime).pos).le
  have := order_length hp
  have := mul_length (j+1) t.val
  have hK : innerCount p + outerCount p + ell p + 1 = trialSize p := rfl
  have h₁' : ((j+1).bits.length+t.val.bits.length+1)^2 ≤ (trialSize p)^2 :=
    Nat.pow_le_pow_left (by omega) _
  have h₂ : (((j+1)*t.val).bits.length+p.bits.length+1)^2 ≤ 4*(trialSize p)^2 := by
    have := Nat.pow_le_pow_left (show ((j+1)*t.val).bits.length+p.bits.length+1 ≤ 2*trialSize p by omega) 2
    linarith
  have : trialSize p ≤ (trialSize p)^3 := Nat.le_self_pow (by decide) _
  have := Nat.pow_le_pow_right (show 0<trialSize p by omega) (show 2≤3 by decide)
  unfold word
  omega

#print axioms trialMultiplier_ok
end CDHDLog.Machine.Public.Explicit
