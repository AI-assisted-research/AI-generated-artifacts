import WireControl

/-! Wiring for group stack manipulation, inversion, multiplication and
both oracle modes. No equality of equivalent encodings is required. -/
noncomputable section
namespace CDHDLog.Circuits.Compiler
open Machine
open scoped Classical
variable {Ω : Type} {A : Bank Ω} {O : Oracle Ω} {P D W : ℕ} {S : Ω → Frame}
    {L : Level} {op : Ops} {desc : Block Ω} {dir : Direction}

theorem main_cost (ho : Correct L op) (hd : Wires A desc) (hl : Len desc (3*W))
    (hs : Ready A P (D+2) W S) (cmd : Instruction)
    (i : ℕ) (hi : i < D) (j : ℕ) (hj : j < W) :
    Can O A (slotCost op.cost W)
      (read (fun v => (move op W dir (desc v) (O v) (S v) cmd).main i) j) := by
  have h (r : ℕ) (hr : r < D+2) := Bank.ready (O:=O) (n:=slotCost op.cost W) (hs.main r hr j hj)
  cases cmd <;> try exact h i (by omega)
  case copy =>
    cases i with
    | zero => exact h 0 (by omega)
    | succ i => exact h i (by omega)
  case save => exact h (i+1) (by omega)
  case restore =>
    cases i with
    | zero => exact Bank.ready (hs.aux 0 (by omega) j hj)
    | succ i => exact h i (by omega)
  case invert =>
    cases i with
    | zero =>
      have hh := invoke (O:=O) op.neg ho.neg (hd.join (hs.peek 0 (by omega)) hl)
        (hl.join (m:=W) (fun _ => take_length _))
      exact (hh j).mono (m:=slotCost op.cost W) (by unfold slotCost Ops.cost; omega)
    | succ i => exact h (i+1) (by omega)
  case multiply =>
    cases i with
    | zero =>
      have hh := invoke (O:=O) op.mul ho.mul (hs.operands hd hl)
        (k:=3*W+W+W) (fun v => by simp [hl v,add_assoc])
      exact (hh j).mono (m:=slotCost op.cost W) (by unfold slotCost Ops.cost; omega)
    | succ i => exact h (i+2) (by omega)
  case query =>
    cases dir with
    | reverse => exact h (i+1) (by omega)
    | forward =>
      cases i with
      | zero =>
        have hh := query (O:=O) W ((hs.peek 0 (by omega)).join
          (hs.peek 1 (by omega)) (k:=W) (fun _ => take_length _))
          (k:=W+W) (fun _ => by simp [join])
        exact (hh j).mono (m:=slotCost op.cost W) (by unfold slotCost; omega)
      | succ i => exact h (i+2) (by omega)

theorem aux_cost (hs : Ready A P (D+2) W S) (cmd : Instruction)
    (i : ℕ) (hi : i < D) (j : ℕ) (hj : j < W) :
    Can O A (slotCost op.cost W)
      (read (fun v => (move op W dir (desc v) (O v) (S v) cmd).aux i) j) := by
  have h (r : ℕ) (hr : r < D+2) := Bank.ready (O:=O) (n:=slotCost op.cost W) (hs.aux r hr j hj)
  cases cmd <;> try exact h i (by omega)
  case save =>
    cases i with
    | zero => exact Bank.ready (hs.main 0 (by omega) j hj)
    | succ i => exact h i (by omega)
  case restore => exact h (i+1) (by omega)
  case query => cases dir <;> exact h i (by omega)

theorem move_cost (ho : Correct L op) (hd : Wires A desc) (hl : Len desc (3*W))
    (hs : Ready A P (D+2) W S) (cmd : Instruction) :
    Costed O A (slotCost op.cost W) P D W
      (fun v => move op W dir (desc v) (O v) (S v) cmd) :=
  Costed.mk (pc_cost ho hd hl hs cmd) (bits_cost hs cmd)
    (main_cost ho hd hl hs cmd) (aux_cost hs cmd)

#print axioms move_cost
end CDHDLog.Circuits.Compiler
