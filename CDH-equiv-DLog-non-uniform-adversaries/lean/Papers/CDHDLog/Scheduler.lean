import Orders
import Candidates
import RootMachine

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5. Scheduling ordinary operations and the four certified hidden
subroutines. Every source address refers to a finite list of commands.
The assembler resolves loops and continuations against that same list.
-/

noncomputable section
namespace CDHDLog.Machine.Public

/-- All instructions except oracle calls. Addresses name source commands. -/
inductive Basic where
  | put (i : Tape) (b : Bool) (next : ℕ)
  | read (i : Tape) (empty ifFalse ifTrue : ℕ)
  | copy (next : ℕ)
  | save (next : ℕ)
  | restore (next : ℕ)
  | invert (next : ℕ)
  | multiply (next : ℕ)
  | equal (yes no : ℕ)

def Basic.emit (r : ℕ → ℕ) : Basic → Instruction
  | .put i b j => .put i b (r j)
  | .read i e z o => .read i (r e) (r z) (r o)
  | .copy j => .copy (r j)
  | .save j => .save (r j)
  | .restore j => .restore (r j)
  | .invert j => .invert (r j)
  | .multiply j => .multiply (r j)
  | .equal j l => .equal (r j) (r l)

inductive Command where
  | basic (op : Basic)
  | horner (next : ℕ)
  | trial (tape : Tape) (yes no : ℕ)
  | root (next : ℕ)
  | project (next : ℕ)
  | halt

abbrev Schedule := List Command

def Command.emit (r : ℕ → ℕ) (i : ℕ) : Command → Program
  | .basic b => [b.emit r]
  | .horner j => hornerCode i (r j)
  | .trial t j k => trialCode t i (r j) (r k)
  | .root j => Bank.loop RootCode.action (r j) i
  | .project j => Bank.loop CantorCode.digitBlock (r j) i
  | .halt => [.halt]

/-- The target address of a command depends only on the prefix preceding it. -/
def advance (i : ℕ) (c : Command) := i + (c.emit id i).length

theorem advance_eq (i : ℕ) (c : Command) (r : ℕ → ℕ) :
    advance i c = i + (c.emit r i).length := by
  cases c <;> rfl

def address (s : Schedule) (k : ℕ) := (s.take k).foldl advance 0

def blocks (r : ℕ → ℕ) : Schedule → ℕ → Program
  | [],_ => []
  | c :: cs,i => c.emit r i ++ blocks r cs (advance i c)

def assemble (s : Schedule) := blocks (address s) s 0

theorem layout (r : ℕ → ℕ) (s : Schedule) (i : ℕ) (program : Program)
    (h : At program i (blocks r s i)) (k : ℕ) {c : Command} (hc : s[k]? = some c) :
    let j := (s.take k).foldl advance i
    At program j (c.emit r j) := by
  induction s generalizing i k with
  | nil => simp at hc
  | cons a s ih =>
    cases k with
    | zero =>
      simp at hc
      subst a
      exact h.left
    | succ k =>
      have hr := h.right
      rw [← advance_eq] at hr
      exact ih _ hr k hc

theorem position {s : Schedule} {k : ℕ} {c : Command} (h : s[k]? = some c) :
    At (assemble s) (address s k) (c.emit (address s) (address s k)) :=
  layout (address s) s 0 (assemble s) ⟨[],by simp [assemble]⟩ k h

#print axioms position
end CDHDLog.Machine.Public
