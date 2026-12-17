import PublicUpdate

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5. Public Cantor addition and double-and-add. These operations are
needed to test the order of the public generator B and scan public
candidate multiples. The compiled operations have zero query cost.
-/
noncomputable section
namespace CDHDLog.Machine.Public.Explicit
open Bits Bits.Regs CantorCode

def addPublic (twice : Bool) := transfer (instruction twice)
def addCost (twice : Bool) := transferCost (instruction twice)

def digit : Bool → Fragment
  | false => addPublic true
  | true => (addPublic true).seq (addPublic false)

def perBit := addCost true + addCost false

def scalar := fold fun b => step 14 (digit b)
def elapsed (p k : ℕ) :=
  k.bits.length * ((perBit + 44*(14+1)+18)*weight p+12*k.bits.length+2)+3

variable {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (a : Fin 4 → ZMod p) (J : Jacobian (quintic a)) (x y : Reduced (quintic a))
include hp

theorem addition (twice : Bool) :
    let := J.law
    Update (addPublic twice) (addCost twice) (pack a x y) (pack a x ((if twice then y else x)+y)) := by
  dsimp only
  rw [← assignment a J x y twice]
  exact transfer_update hp _ _

theorem digit_ok (b : Bool) (k : ℕ) :
    let := J.law
    Update (digit b) perBit (pack a x (k • x)) (pack a x (Nat.bit b k • x)) := by
  let := J.law
  have hd := addition hp a J x (k • x) true
  have ha := addition hp a J x (k • x + k • x) false
  dsimp only at ha hd ⊢
  cases b
  · rw [show Nat.bit false k = k+k by simp [Nat.bit,two_mul],add_smul]
    exact hd.mono (Nat.le_add_right _ _)
  · rw [show Nat.bit true k = k+k+1 by simp [Nat.bit,two_mul],add_smul,add_smul,one_smul,add_comm _ x]
    exact hd.seq ha

theorem scalar_ok (k : ℕ) (r : File) :
    let := J.law
    BitEffect scalar (atRest (k.bits :: (frame (pack a x 0) ++ r)))
      (atRest (frame (pack a x (k • x)) ++ r)) (elapsed p k) := by
  let := J.law
  have he := iterate (fun z : ℕ => pack a x (z • x))
    (fun z b => Nat.bit b z) (fun z b => digit_ok hp a J x b z) k.bits.reverse 0 r
  rw [zero_smul,binary_fold,List.length_reverse,List.reverse_reverse] at he
  exact he

/-- The complete public scalar computation, assembled to the original
four-bit-stack, two-group-stack instruction set. Tape 3 holds the encoded
result frame and the source-level contract also preserves the group data. -/
theorem scalar_machine (k : ℕ) (r : File) (P : Presentation p) (xs ys : List P.G) :
    let := J.law
    ∃ (s : State P.G), run P .forward (assemble scalar.close)
      {bits := atRest (k.bits :: (frame (pack a x 0) ++ r)),main := xs,aux := ys}
      (elapsed p k) = some s ∧ (assemble scalar.close)[s.pc]? = some .halt ∧
        s.queries = 0 ∧ s.bits 3 = encode (frame (pack a x (k • x)) ++ r) := by
  obtain ⟨s,hr,hh,hq,ho⟩ := (scalar_ok hp a J x k r p P xs ys).machine
  exact ⟨s,hr,hh,Nat.eq_zero_of_le_zero hq,ho⟩

#print axioms addition
#print axioms scalar_machine
end CDHDLog.Machine.Public.Explicit
