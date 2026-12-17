import Framed
import SubSteps

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5. Loading and restoring the hidden-loop bit tapes from a public
register file. Preserving the live file is charged in full.
-/
noncomputable section
namespace CDHDLog.Machine.Public.Hidden
open Bits Bits.Regs

def prepare := ((((pop 3 1).seq (pop 3 0)).seq (move 0 2)).seq (move 1 0)).seq (move 3 1)
def finish := (clearTape 2).seq (move 1 3)

def reserve (r : File) := words [] (encode r).reverse [] []

theorem arrange (p : ℕ) (r : File) (bs : Word) :
    Bank.registers p (reserve r) bs =
      words bs (encode r).reverse (p-2).bits.reverse [] := by
  funext k; fin_cases k <;> rfl

theorem prepare_ok (bs : Word) (p : ℕ) (r : File) :
    BitEffect prepare (atRest (bs.reverse::(p-2).bits::r)) (Bank.registers p (reserve r) bs)
      (5*bs.length+5*(p-2).bits.length+2*(encode r).length+9) := by
  have hh := (read1 bs.reverse [] [] ((p-2).bits::r)).seq (read0 _ _ _ _)
  have h₁ := reverse_into (i := 0) (j := 2) (by decide)
    (words [] bs.reverse [] (encode r)) (p-2).bits []
  rw [pair,set0,set2,pair,set0,set2,List.append_nil] at h₁
  have h₂ := reverse_into (i := 1) (j := 0) (by decide)
    (words [] [] (p-2).bits.reverse (encode r)) bs.reverse []
  rw [pair,set1,set0,pair,set1,set0,List.append_nil,List.reverse_reverse] at h₂
  have h₃ := reverse_into (i := 3) (j := 1) (by decide)
    (words bs [] (p-2).bits.reverse []) (encode r) []
  rw [pair,set3,set1,pair,set3,set1,List.append_nil] at h₃
  have he := ((hh.seq h₁).seq h₂).seq h₃
  rw [List.length_reverse] at he
  rw [arrange]
  exact he.mono (by omega)

theorem finish_ok (p : ℕ) (r : File) :
    BitEffect finish (Bank.registers p (reserve r) []) (atRest r)
      (3*(p-2).bits.length+2*(encode r).length+2) := by
  have hh := clearTape_ok (reserve r) 2 (p-2).bits.reverse
  unfold reserve at hh
  rw [set2,set2,List.length_reverse] at hh
  have he := reverse_into (i := 1) (j := 3) (by decide)
    (words [] [] [] []) (encode r).reverse []
  rw [pair,set1,set3,pair,set1,set3,List.append_nil,List.reverse_reverse,List.length_reverse] at he
  rw [arrange]
  exact (hh.seq he).mono (by omega)

theorem length_encode (r : File) : (encode r).length ≤ load r := by
  induction r with
  | nil => exact le_rfl
  | cons a r ih =>
    simp [encode,load,store,tagged,List.length_flatMap]
    omega

#print axioms prepare_ok
end CDHDLog.Machine.Public.Hidden
