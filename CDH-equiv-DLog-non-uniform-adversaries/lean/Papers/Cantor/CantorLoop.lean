import BinaryLoop

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5.2. Double-and-add in Cantor coordinates. The base point and the four
model coefficients are held fixed over the full loop.
-/

noncomputable section
namespace CDHDLog.Machine
variable {n m p : ℕ} [Fact p.Prime]

def FieldExpr.reindex (r : Fin n → Fin m) : FieldExpr n → FieldExpr m
  | .one => .one
  | .var i => .var (r i)
  | .neg x => .neg (reindex r x)
  | .add x y => .add (reindex r x) (reindex r y)
  | .mul x y => .mul (reindex r x) (reindex r y)
  | .inv x => .inv (reindex r x)

theorem FieldExpr.eval_reindex (r : Fin n → Fin m) (x : FieldExpr n) (e : Fin m → ZMod p) :
    (x.reindex r).eval e = x.eval (e ∘ r) := by
  induction x <;> simp [reindex,eval, *]

def Decision.reindex (r : Fin n → Fin m) : Decision n → Decision m
  | .leaf x => .leaf (x.reindex r)
  | .test x y a b => .test (x.reindex r) (y.reindex r) (reindex r a) (reindex r b)

theorem Decision.eval_reindex (r : Fin n → Fin m) (x : Decision n) (e : Fin m → ZMod p) :
    (x.reindex r).eval e = x.eval (e ∘ r) := by
  induction x <;> simp [reindex,eval,FieldExpr.eval_reindex, *]

namespace CantorCode
open Bank

def sumWire (k : Fin 5) := (wire_program k).choose

def argument (twice : Bool) (k : Fin 14) : Fin 14 :=
  if twice then if h : 4 ≤ k.val ∧ k.val < 9 then ⟨k.val+5, by omega⟩ else k else k

def instruction (twice : Bool) (k : Fin 14) : Decision 14 :=
  if h : k.val < 9 then .leaf (.var k)
  else (sumWire ⟨k.val-9,by omega⟩).reindex (argument twice)

variable (a : Fin 4 → ZMod p) (J : Jacobian (quintic a)) (x y : Reduced (quintic a))

theorem argument_correct (twice : Bool) :
    pack a x y ∘ argument twice = pack a (if twice then y else x) y := by
  funext k
  cases twice <;> fin_cases k <;> rfl

private theorem prefix_eq (z : Reduced (quintic a)) (k : Fin 14) (h : k.val < 9) :
    pack a x y k = pack a x z k := by
  rcases k with ⟨k,hk⟩
  change k < 9 at h
  interval_cases k <;> simp [pack]

private theorem suffix_eq (k : Fin 14) (h : ¬ k.val < 9) :
    wire y ⟨k.val-9,by omega⟩ = pack a x y k := by
  fin_cases k <;> first | exact False.elim (h (by decide)) | rfl

theorem assignment (twice : Bool) :
    let := J.law
    eval (instruction twice) (pack a x y) = pack a x ((if twice then y else x) + y) := by
  let := J.law
  dsimp only
  funext k
  unfold eval instruction
  split
  · exact prefix_eq a x y _ k (by assumption)
  · rw [Decision.eval_reindex,argument_correct]
    unfold sumWire
    rw [(wire_program _).choose_spec p a J _ _]
    exact suffix_eq a x _ k (by assumption)

def addBlock (twice : Bool) := transfer (instruction twice)
def addBound (twice : Bool) := bound (emit (instruction twice))

def digitBlock : Bool → Block
  | false => addBlock true
  | true => (addBlock true).thenDo (addBlock false)

def digitBound := addBound true + addBound false

variable (P : Presentation p)

theorem add_update (hp : 2 < p) (twice : Bool) :
    let := J.law
    Update P (addBlock twice) (addBound twice) (pack a x y)
      (pack a x ((if twice then y else x) + y)) := by
  dsimp only
  rw [← assignment a J x y twice]
  exact transfer_update hp _

theorem digit_update (hp : 2 < p) (b : Bool) (k : ℕ) :
    let := J.law
    Update P (digitBlock b) digitBound (pack a x (k • x)) (pack a x (Nat.bit b k • x)) := by
  let := J.law
  have hd := add_update a J x (k • x) P hp true
  have ha := add_update a J x (k • x+k • x) P hp false
  dsimp only at ha hd ⊢
  cases b
  · rw [show Nat.bit false k = k+k by simp [Nat.bit,two_mul],add_smul]
    exact hd.mono (Nat.le_add_right _ _)
  · rw [show Nat.bit true k = k+k+1 by simp [Nat.bit,two_mul],add_smul,add_smul,one_smul,add_comm _ x]
    exact hd.seq ha

private theorem digits_value (k : ℕ) :
    k.bits.reverse.foldl (fun j b => Nat.bit b j) 0 = k := by
  induction k using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih =>
    rw [Nat.bits_append_bit n b hn,List.reverse_cons,List.foldl_append,ih]
    rfl

/-- A single code block multiplies a hidden class x by any natural k.
Initially the accumulator is zero. Bit stack 0 contains k most significant
bit first, stack 2 contains p-2 in the same order, and stack 3 is empty.
The base x survives for subsequent projections. -/
theorem projection_machine (hp : 2 < p) (k : ℕ) {code : Program} {i j : ℕ}
    (h : At code i (loop digitBlock j i)) (tail aux : List P.G)
    (bits : Tape → List Bool) (q : ℕ) :
    let := J.law
    ∃ (tail' : List P.G), ∃ t ≤ k.bits.length * (digitBound*ell p + 2)+1,
      ∃ d ≤ k.bits.length * (digitBound*ell p),
        run P .forward code (state P (pack a x 0) tail aux bits k.bits.reverse i q) t =
          some (state P (pack a x (k • x)) tail' aux bits [] j (q+d)) := by
  let := J.law
  have hrun := loop_correct P (fun z : ℕ => pack a x (z • x))
    (fun z b => Nat.bit b z) (fun z b => digit_update a J x P hp b z)
    h tail aux bits k.bits.reverse 0 q
  rw [zero_smul,digits_value,List.length_reverse] at hrun
  exact hrun

#print axioms projection_machine
end CantorCode
end CDHDLog.Machine
