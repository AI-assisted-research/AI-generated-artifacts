import LabelOps
import Framed
import PublicField

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5. Form the group label of a public binary field value without CDH.
The generator remains below the result for use by subsequent comparisons.
-/
noncomputable section
namespace CDHDLog.Machine.Public.Labels
open Bits Bits.Regs

def initZero := ((copy.seq copy).seq invert).seq multiply
def double := copy.seq multiply
def plus := ((save.seq copy).seq restore).seq multiply
def digit (b : Bool) := if b then double.seq plus else double
def encodeTop := initZero.seq (fold digit)
def pushAux := encodeTop.seq save

variable {p : ℕ} [Fact p.Prime] (P : Presentation p)
  (bs : Stacks) (xs ys : List P.G)
local instance : Group P.G := P.group

theorem init_ok :
    Effect P initZero ⟨bs,P.g::xs,ys⟩ ⟨bs,P.label 0::P.g::xs,ys⟩ 4 0 := by
  have hh := (((copy_ok P bs P.g xs ys).seq (copy_ok P bs _ _ _)).seq
    (invert_ok P bs _ _ _)).seq (multiply_ok P bs _ _ _ _)
  have he : P.label 0 = 1 := by rw [P.power,ZMod.val_zero,pow_zero]
  rw [inv_mul_cancel,← he] at hh
  exact hh

theorem plus_ok (z : ZMod p) :
    Effect P plus ⟨bs,P.label z::P.g::xs,ys⟩ ⟨bs,P.label (z+1)::P.g::xs,ys⟩ 4 0 := by
  have hh := (((save_ok P bs (P.label z) (P.g::xs) ys).seq (copy_ok P bs _ _ _)).seq
    (restore_ok P bs _ _ _)).seq (multiply_ok P bs _ _ _ _)
  have he : P.label z * P.g = P.label (z+1) := by
    rw [← Implicit.one_label P,Implicit.add]
  rw [he] at hh
  exact hh

theorem digit_ok (b : Bool) (n : ℕ) :
    Effect P (digit b) ⟨bs,P.label n::P.g::xs,ys⟩
      ⟨bs,P.label (Nat.bit b n)::P.g::xs,ys⟩ 6 0 := by
  have hh := (copy_ok P bs (P.label n) (P.g::xs) ys).seq (multiply_ok P bs _ _ _ _)
  rw [Implicit.add] at hh
  cases b
  · rw [show Nat.bit false n = n+n by simp [Nat.bit,two_mul],Nat.cast_add]
    exact hh.mono (by decide) le_rfl
  · rw [show Nat.bit true n = n+n+1 by simp [Nat.bit,two_mul],Nat.cast_add,Nat.cast_add,Nat.cast_one]
    exact hh.seq (plus_ok P bs xs ys _)

theorem encode_nat (n : ℕ) (r : File) :
    Effect P encodeTop ⟨atRest (n.bits::r),P.g::xs,ys⟩
      ⟨atRest r,P.label n::P.g::xs,ys⟩ (8*n.bits.length+7) 0 := by
  let R : ℕ → Payload P := fun k => (r,P.label k :: P.g :: xs,ys)
  have hh := Effect.fold (P := P) R (fun k b => Nat.bit b k) (fun _ _ => True)
    (body := digit) (C := 6) (Q := 0) (fun b k tail _ =>
      ⟨trivial,digit_ok P (atRest (tail::r)) xs ys b k⟩) n.bits.reverse 0 trivial
  rw [List.reverse_reverse,binary_fold,List.length_reverse,mul_zero] at hh
  simp only [Payload.place,R,Nat.cast_zero,List.singleton_append,List.nil_append] at hh
  have he := (init_ok P (atRest (n.bits::r)) xs ys).seq hh
  apply he.mono
  · exact le_of_eq (by ring)
  · exact le_rfl

theorem encode_word (z : ZMod p) (r : File) :
    Effect P encodeTop ⟨atRest (Explicit.word z::r),P.g::xs,ys⟩
      ⟨atRest r,P.label z::P.g::xs,ys⟩ (8*ell p+7) 0 := by
  have hh := encode_nat P xs ys z.val r
  rw [ZMod.natCast_zmod_val] at hh
  have hl : z.val.bits.length ≤ ell p := by
    rw [Nat.size_eq_bits_len,Nat.size_le]
    exact z.val_lt.trans_le (Nat.le_pow_clog (by decide : 1 < 2) p)
  exact hh.mono (by omega) le_rfl

theorem aux_ok (z : ZMod p) (r : File) :
    Effect P pushAux ⟨atRest (Explicit.word z::r),P.g::xs,ys⟩
      ⟨atRest r,P.g::xs,P.label z::ys⟩ (8*ell p+8) 0 :=
  (encode_word P xs ys z r).seq (save_ok P _ _ _ _)

#print axioms encode_word
end CDHDLog.Machine.Public.Labels
