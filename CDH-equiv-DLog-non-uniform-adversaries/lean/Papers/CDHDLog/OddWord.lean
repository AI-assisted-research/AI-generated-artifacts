import RootSchedule
import Prepare

/-! Obtain the odd part and unary 2-adic depth directly from the public
little-endian order bits. Both are needed for root initialization. -/
noncomputable section
namespace CDHDLog.Machine.Public.Bits.Regs
open Implicit

variable {p : ℕ} [Fact p.Prime]

theorem odd_bits (n : ℕ) (hn : Odd n) :
    n.bits = true :: (n/2).bits := by
  have he : n = Nat.bit true (n/2) := by
    rw [Nat.bit_val,Bool.toNat_true]
    rw [Nat.odd_iff] at hn
    omega
  calc
    _ = (Nat.bit true (n/2)).bits := congrArg Nat.bits he
    _ = _ := Nat.bits_append_bit _ _ (by simp)

theorem shift_bits (n k : ℕ) (hn : 0 < n) :
    (2^k*n).bits = List.replicate k false ++ n.bits := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc,show 2*(2^k*n) = Nat.bit false (2^k*n) by simp [Nat.bit],
      Nat.bits_append_bit _ _ (by intro h; have : 0 < 2^k*n := (by positivity); omega),
      ih,List.replicate_succ,List.cons_append]

theorem oddPart_bits :
    (oddPart p).bits = true :: (oddPart p/2).bits := by
  apply odd_bits
  have hp := (Fact.out : p.Prime).one_lt
  exact Nat.not_even_iff_odd.mp (by rw [even_iff_two_dvd]
                                    exact Nat.not_dvd_ordCompl Nat.prime_two (show p / 2 ≠ 0 by omega))

theorem split_order (hp : 2 < p) :
    p.bits = true :: (List.replicate (depth p) false ++ true :: (oddPart p/2).bits) := by
  have hd : 2^depth p * oddPart p = p/2 := Nat.ordProj_mul_ordCompl_eq_self (p/2) 2
  have hm : 0 < oddPart p := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hd; omega)
  rw [odd_bits p ((Fact.out : p.Prime).odd_of_ne_two hp.ne'),← hd,shift_bits _ _ hm,oddPart_bits]

theorem split_length (hp : 2 < p) :
    depth p + (oddPart p/2).bits.length + 2 = ell p := by
  have he := order_length hp
  rw [split_order hp,List.length_cons,List.length_append,List.length_replicate,List.length_cons] at he
  omega

def zeros := branch 0 (!·) (fun b => if b then pass 0 else write 1 false)

theorem zeros_ok (k : ℕ) (a b d : Word) :
    BitEffect zeros (words (List.replicate k false ++ true :: a) b [] d)
      (words a (List.replicate k false ++ b) [] d) (2*k+3) := by
  induction k generalizing b with
  | zero =>
    simp only [List.replicate_zero,List.nil_append,mul_zero,zero_add]
    apply exit (bit:=true) (tail:=a) (t:=2) rfl rfl
    rw [set0]
    exact pass_ok _ _
  | succ k ih =>
    have he := ih (false::b)
    rw [show List.replicate (k+1) false ++ b = List.replicate k false ++ false::b by
      rw [List.replicate_succ',List.append_assoc,List.singleton_append],
      List.replicate_succ,List.cons_append,show 2*(k+1)+3=1+(1+(2*k+3)) by omega]
    apply repeat_step (bit:=false) (tail:=List.replicate k false ++ true::a) rfl rfl _ he
    rw [set0]
    have hw := write_ok 1 false (words (List.replicate k false ++ true::a) b [] d)
    rw [set1] at hw
    exact hw

def splitBits := (pop 3 0).seq (dispatch 0 fun _ => zeros)

theorem splitBits_ok (hp : 2 < p) (u : File) :
    BitEffect splitBits (atRest (p.bits::u))
      (words (oddPart p/2).bits (List.replicate (depth p) false) [] (encode u))
      (6*(ell p+1)) := by
  have ht := read0 p.bits [] [] u
  rw [order_length hp] at ht
  apply BitEffect.mono (ht.seq (b:=dispatch 0 fun _ => zeros) (u:=1+(2*depth p+3)) ?_)
    (by have := split_length hp; omega)
  apply dispatch_cons (b:=true)
    (l:=List.replicate (depth p) false ++ true :: (oddPart p/2).bits) (split_order hp)
  rw [set0]
  simpa only [List.append_nil] using zeros_ok (depth p) (oddPart p/2).bits [] (encode u)

def oddWord := ((splitBits.seq (clearTape 1)).seq (write 0 true)).seq (push 0 3)

theorem oddWord_ok (hp : 2 < p) (u : File) :
    BitEffect oddWord (atRest (p.bits::u)) (atRest ((oddPart p).bits::u)) (15*(ell p+1)) := by
  have hc := clearTape_ok (words (oddPart p/2).bits [] [] (encode u)) 1
    (List.replicate (depth p) false)
  rw [set1,set1,List.length_replicate] at hc
  have hw := write_ok 0 true (words (oddPart p/2).bits [] [] (encode u))
  rw [set0] at hw
  rw [oddPart_bits]
  apply ((((splitBits_ok hp u).seq hc).seq hw).seq (write0 (true::(oddPart p/2).bits) [] [] u)).mono
  rw [List.length_cons]
  have := split_length hp
  omega

#print axioms oddWord_ok
end CDHDLog.Machine.Public.Bits.Regs
