import Curves

/-!
CDH–DLog, PDF pp. 1–2 and 7–8. A proposed cost model for Theorem 1.
A finite program is chosen once. It has four bit stacks and two stacks
of opaque group elements, with no transition from a group element to bits
except an equality test or the reverse-direction discrete logarithm gate.
-/
noncomputable section
namespace CDHDLog

/-- All group labels are powers of the public generator, uniquely so.
The bijection is used in the semantics and is never passed to a program. -/
structure Presentation (p : ℕ) where
  G : Type
  [group : Group G]
  g : G
  label : ZMod p ≃ G
  power : ∀ a, label a = g ^ a.val

namespace Machine
abbrev Tape := Fin 4

inductive Direction where
  | forward
  | reverse

/-- Code addresses are indices in a finite list. Invalid accesses get stuck. -/
inductive Instruction where
  | put (i : Tape) (b : Bool) (next : ℕ)
  | read (i : Tape) (empty ifFalse ifTrue : ℕ)
  | copy (next : ℕ)
  | save (next : ℕ)
  | restore (next : ℕ)
  | invert (next : ℕ)
  | multiply (next : ℕ)
  | equal (yes no : ℕ)
  | query (next : ℕ)
  | halt

abbrev Program := List Instruction

structure State (G : Type) where
  pc : ℕ := 0
  bits : Tape → List Bool
  main : List G
  aux : List G := []
  queries : ℕ := 0

variable {p : ℕ} (P : Presentation p)
open scoped Classical

/-- A query costs one transition. A reverse query returns a binary exponent.
Bit reads consume the bit, and equality leaves both operands in place. -/
def step (dir : Direction) (code : Program) (s : State P.G) : Option (State P.G) :=
  letI := P.group
  do
    let cmd ← code[s.pc]?
    match cmd with
    | .put i b j => return {s with pc := j, bits := Function.update s.bits i (b :: s.bits i)}
    | .read i e z o =>
      match s.bits i with
      | [] => return {s with pc := e}
      | b :: bs => return {s with pc := if b then o else z, bits := Function.update s.bits i bs}
    | .copy j =>
      let x :: _ := s.main | none
      return {s with pc := j, main := x :: s.main}
    | .save j =>
      let x :: xs := s.main | none
      return {s with pc := j, main := xs, aux := x :: s.aux}
    | .restore j =>
      let x :: xs := s.aux | none
      return {s with pc := j, main := x :: s.main, aux := xs}
    | .invert j =>
      let x :: xs := s.main | none
      return {s with pc := j, main := x⁻¹ :: xs}
    | .multiply j =>
      let x :: y :: xs := s.main | none
      return {s with pc := j, main := (x * y) :: xs}
    | .equal j k =>
      let x :: y :: _ := s.main | none
      return {s with pc := if x = y then j else k}
    | .query j =>
      match dir with
      | .forward =>
        let x :: y :: xs := s.main | none
        let z := P.label (P.label.symm x * P.label.symm y)
        return {s with pc := j, main := z :: xs, queries := s.queries + 1}
      | .reverse =>
        let x :: xs := s.main | none
        let bs := (P.label.symm x).val.bits
        return {s with pc := j, main := xs, bits := Function.update s.bits 2 bs,
                        queries := s.queries + 1}
    | .halt => return s

def run (dir : Direction) (code : Program) (start : State P.G) (time : ℕ) :=
  (fun s : Option (State P.G) => s.bind (step P dir code))^[time] (some start)

def inputs (p : ℕ) (advice : List Bool) (i : Tape) :=
  if i = 0 then p.bits else if i = 1 then advice else []

/-- Halting is absorbing, so the final state can be checked at the time bound. -/
def solvesLog (code : Program) (a : ZMod p) (advice : List Bool) (time budget : ℕ) : Prop :=
  let start : State P.G := {bits := inputs p advice, main := [P.g, P.label a]}
  ∃ s, run P .forward code start time = some s ∧ code[s.pc]? = some .halt ∧
    s.queries ≤ budget ∧ s.bits 3 = a.val.bits

def solvesCDH (code : Program) (a b : ZMod p) (time : ℕ) : Prop :=
  let start : State P.G := {bits := inputs p [], main := [P.label a, P.label b, P.g]}
  ∃ s, run P .reverse code start time = some s ∧ code[s.pc]? = some .halt ∧
    s.queries = 1 ∧ s.main.head? = some (P.label (a * b))
end Machine

/-- Single deterministic program, polynomial time and quartic CDH query bound.
The advice can depend only on p. For the finite exceptional primes it may be empty. -/
def Forward : Prop :=
  ∃ (code : Machine.Program) (time : Polynomial ℕ) (C : ℕ),
    ∀ p : ℕ, p.Prime → ∃ σ : List Bool, σ.length ≤ 4 * ell p ∧
      ∀ (P : Presentation p) (a : ZMod p),
        Machine.solvesLog P code a σ (time.eval (ell p)) (C * ell p ^ 4)

/-- Reverse direction, no advice and exactly one discrete logarithm query. -/
def Reverse : Prop :=
  ∃ (code : Machine.Program) (time : Polynomial ℕ),
    ∀ p : ℕ, p.Prime → ∀ (P : Presentation p) (a b : ZMod p),
      Machine.solvesCDH P code a b (time.eval (ell p))

def Theorem1 : Prop := (RiemannHypothesis → Forward) ∧ Reverse

end CDHDLog
