import LabelAccess
import Reframe

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5.2. Compare one public field word with a fixed hidden register. The
public word is consumed, the label stacks are unchanged, and execution
continues in the selected branch. No CDH calls are needed.
-/
noncomputable section
namespace CDHDLog.Machine.Public.Labels
open Bits Bits.Regs
open scoped Classical

def clean := discard.seq discard
def compareAt (i : ℕ) (yes no : Fragment) :=
  (encodeTop.seq (duplicate (i+2))).seq (equal (clean.seq yes) (clean.seq no))

variable {p : ℕ} [Fact p.Prime] (P : Presentation p)
    (xs ys : List P.G) (x y : ZMod p) (r : File)

theorem clean_ok (a b : P.G) :
    Effect P clean ⟨atRest r,a::b::P.g::xs,ys⟩ ⟨atRest r,P.g::xs,ys⟩ 8 0 :=
  (discard_ok P _ a b _ _).seq (discard_ok P _ b P.g _ _)

theorem compare_ok {i : ℕ} (hi : xs[i]? = some (P.label y))
    {yes no : Fragment} {z : Frame P.G} {T D : ℕ}
    (h : Effect P (if x=y then yes else no) ⟨atRest r,P.g::xs,ys⟩ z T D) :
    Effect P (compareAt i yes no) ⟨atRest (Explicit.word x::r),P.g::xs,ys⟩ z
      (8*ell p+7+(1+19*(i+2))+(1+(8+T))) D := by
  have he := (encode_word P xs ys x r).seq
    (duplicate_ok P (atRest r) (P.label y) _ _ (i+2) hi)
  have hc : Effect P (if P.label y=P.label x then clean.seq yes else clean.seq no)
      ⟨atRest r,P.label y::P.label x::P.g::xs,ys⟩ z (8+T) D := by
    simp only [P.label.injective.eq_iff,eq_comm (a := y)]
    have hh := (clean_ok P xs ys r (P.label y) (P.label x)).seq h
    rw [zero_add] at hh
    split_ifs at * <;> exact hh
  have hh := he.seq (equal_ok P (atRest r) (P.label y) (P.label x) (P.g::xs) ys hc)
  simpa only [zero_add,compareAt] using hh

def rest (r : File) (b : Bool) := words [b] [] [] (encode r)

theorem report_ok (b : Bool) :
    Effect P (write 0 b) ⟨atRest r,P.g::xs,ys⟩ ⟨rest r b,P.g::xs,ys⟩ 1 0 := by
  have hh := write_ok 0 b (words [] [] [] (encode r))
  rw [set0] at hh
  exact hh p P _ _

def reject (n : ℕ) := (remove n).seq (write 0 false)

theorem reject_ok (zs : List (ZMod p)) :
    Effect P (reject zs.length)
      ⟨atRest (zs.map Explicit.word ++ r),P.g::xs,ys⟩ ⟨rest r false,P.g::xs,ys⟩
      (load (zs.map Explicit.word)+3) 0 := by
  have hh := remove_ok (zs.map Explicit.word) r []
  rw [List.length_map] at hh
  exact (hh p P (P.g::xs) ys).seq (report_ok P xs ys r false)

#print axioms compare_ok
end CDHDLog.Machine.Public.Labels
