import TrialLoad
import ClearProjection

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5.2. Scaling a hidden field value by an arbitrary public residue uses
only group multiplication. A copy of the public scalar remains available.
-/
noncomputable section
namespace CDHDLog.Machine.Public.Labels
open Bits Bits.Regs Explicit

variable {p : ℕ} [Fact p.Prime] (P : Presentation p)
    (bs : Stacks) (xs ys : List P.G) (x : ZMod p)
local instance : Group P.G := P.group

theorem init_any : Effect P initZero ⟨bs,P.label x::xs,ys⟩
    ⟨bs,P.label 0::P.label x::xs,ys⟩ 4 0 := by
  have hh := (((copy_ok P bs (P.label x) xs ys).seq (copy_ok P bs _ _ _)).seq
    (invert_ok P bs _ _ _)).seq (multiply_ok P bs _ _ _ _)
  have he : P.label 0 = 1 := by rw [P.power,ZMod.val_zero,pow_zero]
  rw [inv_mul_cancel,← he] at hh
  exact hh

theorem scale_digit (b : Bool) (n : ℕ) :
    Effect P (digit b) ⟨bs,P.label (n*x)::P.label x::xs,ys⟩
      ⟨bs,P.label ((Nat.bit b n)*x)::P.label x::xs,ys⟩ 6 0 := by
  have hh := (copy_ok P bs (P.label (n*x)) (P.label x::xs) ys).seq (multiply_ok P bs _ _ _ _)
  rw [Implicit.add] at hh
  cases b
  · rw [show Nat.bit false n = n+n by simp [Nat.bit,two_mul],Nat.cast_add,add_mul]
    exact hh.mono (by decide) le_rfl
  · rw [show Nat.bit true n = n+n+1 by simp [Nat.bit,two_mul],Nat.cast_add,Nat.cast_add,
      Nat.cast_one,add_mul,add_mul,one_mul]
    have ht := hh.seq (upper_ok P bs _ _ _ _)
    rw [Implicit.add] at ht
    exact ht

theorem scale_top (r : ZMod p) (u : File) :
    Effect P encodeTop ⟨atRest (word r::u),P.label x::xs,ys⟩
      ⟨atRest u,P.label (r*x)::P.label x::xs,ys⟩ (8*ell p+7) 0 := by
  let R : ℕ → Payload P := fun k => (u,P.label (k*x) :: P.label x :: xs,ys)
  have hh := Effect.fold (P := P) R (fun k b => Nat.bit b k) (fun _ _ => True)
    (body := digit) (C := 6) (Q := 0) (fun b k tail _ =>
      ⟨trivial,scale_digit P (atRest (tail::u)) xs ys x b k⟩) r.val.bits.reverse 0 trivial
  rw [List.reverse_reverse,binary_fold,List.length_reverse,mul_zero] at hh
  simp only [Payload.place,R,Nat.cast_zero,zero_mul,List.singleton_append,List.nil_append,
    ZMod.natCast_zmod_val] at hh
  have he := (init_any P (atRest (word r::u)) xs ys x).seq hh
  have hl : r.val.bits.length ≤ ell p := by
    rw [Nat.size_eq_bits_len,Nat.size_le]
    exact r.val_lt.trans_le (Nat.le_pow_clog (by decide : 1 < 2) p)
  apply he.mono
  · omega
  · exact le_rfl

def scale := (((((pick 0).seq swap).seq encodeTop).seq swap).seq discard).seq swap

theorem scale_ok (hp : 2 < p) (r : ZMod p) (u : File) :
    let b := atRest (word r::u)
    Framed P scale ⟨b,P.g::P.label x::xs,ys⟩ ⟨b,P.g::P.label (r*x)::xs,ys⟩
      (20*ell p+74) 0 := by
  apply Framed.of_effect
  intro tail
  have h₁ := pick_ok [] (word r) u p P (P.g::P.label x::(xs++tail)) ys
  have h₂ := scale_top P (P.g::(xs++tail)) ys x r (word r::u)
  have he := ((((h₁.seq (swap_ok P _ _ _ _ _)).seq h₂).seq (swap_ok P _ _ _ _ _)).seq
    (discard_ok P _ _ _ _ _)).seq (swap_ok P _ _ _ _ _)
  simp only [load] at he
  exact he.mono (by have := (word_bound r).trans_eq (order_length hp); omega) le_rfl

#print axioms scale_ok
end CDHDLog.Machine.Public.Labels
