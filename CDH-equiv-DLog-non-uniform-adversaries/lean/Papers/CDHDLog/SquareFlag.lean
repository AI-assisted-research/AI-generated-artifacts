import RootBits
import Countdown
import ModularPower

/-! Public Euler criterion. Determine exactly which offsets the
nonsquare search accepts, including the zero case. -/
noncomputable section
namespace CDHDLog.Machine.Public.Bits.Regs
open Implicit

variable {p : ℕ} [Fact p.Prime]

def halfWord := ((pop 3 0).seq (dispatch 0 fun _ => pass 0)).seq (push 0 3)

theorem halfWord_ok (hp : 2 < p) (u : File) :
    BitEffect halfWord (atRest (p.bits::u)) (atRest ((p/2).bits::u))
      (6*p.bits.length+8) := by
  have he : BitEffect (dispatch 0 fun _ => pass 0) (words p.bits [] [] (encode u))
      (words (p/2).bits [] [] (encode u)) (1+2) := by
    apply dispatch_cons (b:=true) (l:=(p/2).bits)
      (odd_bits p ((Fact.out : p.Prime).odd_of_ne_two hp.ne'))
    rw [set0]
    exact pass_ok _ _
  exact (((read0 p.bits [] [] u).seq he).seq (write0 _ [] [] u)).mono
    (by have := bits_mono (Nat.div_le_self p 2); omega)

theorem predecessor_ok (n : ℕ) (u : File) :
    BitEffect decrement (atRest (n.bits::u)) (atRest ((n-1).bits::u))
      (20*n.bits.length+46) := by
  have h := (unit_word [] (n.bits::u)).seq (diff_ok 1 n u)
  rw [show (1:ℕ).bits.length = 1 by decide] at h
  exact h.mono (by omega)

theorem publicPower_ok (x : ZMod p) (k : ℕ) (hk : k.bits.length ≤ p.bits.length) (u : File) :
    BitEffect power (atRest (k.bits::x.val.bits::p.bits::u))
      (atRest ((x^k).val.bits::p.bits::u)) (256800*(p.bits.length+1)^3) := by
  have hv : (x^k).val = x.val^k%p := by
    rw [← ZMod.val_natCast,Nat.cast_pow,ZMod.natCast_zmod_val]
  rw [hv]
  apply (power_ok k x.val p (Fact.out : p.Prime).one_lt x.val_lt u).mono
  have := Nat.pow_le_pow_left (show k.bits.length+p.bits.length+1 ≤ 2*(p.bits.length+1) by omega) 3
  linarith

theorem euler_accept (hp : 2 < p) (x : ZMod p) :
    p-1 = (x^(p/2)).val ↔ x ≠ 0 ∧ x^(p/2) ≠ 1 := by
  have hn : (-1 : ZMod p).val = p-1 := by
    cases p with
    | zero => omega
    | succ k => exact ZMod.val_neg_one k
  by_cases hx : x = 0
  · rw [hx,zero_pow (by omega : p/2 ≠ 0),ZMod.val_zero]
    simp [show p-1 ≠ 0 by omega]
  rcases ZMod.pow_div_two_eq_neg_one_or_one p hx with h|h
  · rw [h,ZMod.val_one]
    simp [show p-1 ≠ 1 by omega]
  · have hh : (-1 : ZMod p) ≠ 1 := by
      intro h1
      rw [h1,ZMod.val_one] at hn
      omega
    simp [h,hn,hx,hh]

def eulerWords := (((((((pick 4).seq (pick 1)).seq (pick 1)).seq halfWord).seq
  power).seq under).seq (pick 5)).seq decrement

theorem eulerWords_ok (hp : 2 < p) (x z h : ZMod p) (i : ℕ)
    (hi : i.bits.length ≤ p.bits.length) (u : File) :
    let v := x.val.bits::i.bits::z.val.bits::h.val.bits::p.bits::u
    BitEffect eulerWords (atRest v) (atRest ((p-1).bits::(x^(p/2)).val.bits::v))
      (258000*(p.bits.length+1)^3) := by
  let v := x.val.bits::i.bits::z.val.bits::h.val.bits::p.bits::u
  have hh := (((pick_ok [x.val.bits,i.bits,z.val.bits,h.val.bits] p.bits u).seq
    (pick_ok [p.bits] x.val.bits _)).seq (pick_ok [x.val.bits] p.bits _)).seq
    (halfWord_ok hp _)
  have he := (hh.seq (publicPower_ok x (p/2) (bits_mono (Nat.div_le_self p 2)) v)).seq
    (under_ok (x^(p/2)).val.bits p.bits v)
  have ht := (he.seq
    (pick_ok [(x^(p/2)).val.bits,x.val.bits,i.bits,z.val.bits,h.val.bits] p.bits u)).seq
    (predecessor_ok p _)
  simp only [load] at ht
  apply ht.mono
  have := bits_mono x.val_lt.le
  have := bits_mono z.val_lt.le
  have := bits_mono h.val_lt.le
  have := bits_mono (x^(p/2)).val_lt.le
  have : p.bits.length+1 ≤ (p.bits.length+1)^3 := Nat.le_self_pow (by decide) _
  omega

#print axioms eulerWords_ok
end CDHDLog.Machine.Public.Bits.Regs
