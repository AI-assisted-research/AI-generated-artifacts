import WireCells

/-! A circuit state has arbitrary tails on its two group stacks.
Only a bounded prefix of either stack or any bit tape is materialized.
Malformed operands can occur on inactive branches. -/
noncomputable section
namespace CDHDLog.Circuits.Compiler
open Machine

structure Ops where
  mul : Net
  neg : Net
  eqs : Net

def Ops.cost (op : Ops) := op.mul.cost + op.neg.cost + op.eqs.cost

structure Correct (L : Level) (op : Ops) : Prop where
  mul : op.mul.ordinary
  neg : op.neg.ordinary
  eqs : op.eqs.ordinary
  ok : ∀ d a b x y, L.repr d a x → L.repr d b y →
    L.repr d (a + b) (op.mul.run (L.desc d ++ x ++ y)) ∧
    L.repr d (-a) (op.neg.run (L.desc d ++ x)) ∧
    op.eqs.run (L.desc d ++ x ++ y) = [decide (a = b)]

abbrev Words := ℕ → Bits
def push (v : Bits) (x : Words) : Words
  | 0 => v
  | j+1 => x j
def pop (x : Words) : Words := fun j => x (j+1)

structure Frame where
  pc : ℕ
  bits : Tape → Cells
  main : Words
  aux : Words

def move (op : Ops) (w : ℕ) (dir : Direction) (desc : Bits) (O : Bits → Bits)
    (s : Frame) : Instruction → Frame
  | .put i b j => {s with pc := j, bits := Function.update s.bits i (consCell b (s.bits i))}
  | .read i e z o =>
      {s with pc := if s.bits i 0 true then (if s.bits i 0 false then o else z) else e,
              bits := Function.update s.bits i (popCell (s.bits i))}
  | .copy j => {s with pc := j, main := push (s.main 0) s.main}
  | .save j => {s with pc := j, main := pop s.main, aux := push (s.main 0) s.aux}
  | .restore j => {s with pc := j, main := push (s.aux 0) s.main, aux := pop s.aux}
  | .invert j =>
      {s with pc := j, main := push (op.neg.run (desc ++ take w (s.main 0))) (pop s.main)}
  | .multiply j =>
      {s with pc := j, main := push
               (op.mul.run (desc ++ take w (s.main 0) ++ take w (s.main 1))) (pop (pop s.main))}
  | .equal j k =>
      {s with pc := if (op.eqs.run (desc ++ take w (s.main 0) ++ take w (s.main 1)))[0]?.getD false
               then j else k}
  | .query j =>
      match dir with
      | .forward => {s with pc := j, main := push
                                (take w (O (take w (s.main 0) ++ take w (s.main 1)))) (pop (pop s.main))}
      | .reverse => {s with pc := j, main := pop s.main,
                                bits := Function.update s.bits 2 (binary w (take w (O (take w (s.main 0)))))}
  | .halt => s

def advance (op : Ops) (w : ℕ) (dir : Direction) (code : Program)
    (desc : Bits) (O : Bits → Bits) (s : Frame) : Frame :=
  move op w dir desc O s (code[s.pc]?.getD .halt)

abbrev Label (L : Level) (d : L.D) := Multiplicative (ZMod (L.p d))

def Stack (L : Level) (d : L.D) (x : Words) : List (Label L d) → Prop
  | [] => True
  | y::ys => L.repr d (Multiplicative.toAdd y) (x 0) ∧ Stack L d (pop x) ys

theorem Stack.push {L : Level} {d : L.D} {x : Words} {ys : List (Label L d)}
    {u : Bits} {y : Label L d} (h : Stack L d x ys)
    (hr : L.repr d (Multiplicative.toAdd y) u) : Stack L d (push u x) (y::ys) := ⟨hr,h⟩

structure Matches (L : Level) (d : L.D) (s : Frame) (t : State (Label L d)) : Prop where
  pc : s.pc = t.pc
  bits : s.bits = fun i => cells (t.bits i)
  main : Stack L d s.main t.main
  aux : Stack L d s.aux t.aux

def correctOracle (dir : Direction) (L : Level) (d : L.D) (O : Bits → Bits) : Prop :=
  match dir with
  | .forward => cdh L d O
  | .reverse => dlog L d O

end CDHDLog.Circuits.Compiler
