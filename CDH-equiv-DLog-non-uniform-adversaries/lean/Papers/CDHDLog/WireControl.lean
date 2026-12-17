import WirePorts

/-! The address and bit-stack outputs of a fixed instruction. -/
noncomputable section
namespace CDHDLog.Circuits.Compiler
open Machine
open scoped Classical
variable {Ω : Type} {A : Bank Ω} {O : Oracle Ω} {P D W : ℕ} {S : Ω → Frame}
    {L : Level} {op : Ops} {desc : Block Ω} {dir : Direction}

def slotCost (c w : ℕ) := 2*c + w*(1+w+w+18) + 10*w + 99

theorem jump {x : Signal Ω} {n : ℕ} (h : Can O A n x) (t f i : ℕ) :
    Can O A (2*n+3+3+12) (fun w => decide ((if x w then t else f) = i)) := by
  have he : (fun w => decide ((if x w then t else f) = i)) =
      (fun w => if x w then decide (t=i) else decide (f=i)) := by
    funext w; cases x w <;> simp
  rw [he]
  exact mux h (constant _) (constant _)

theorem Ready.operands (hs : Ready A P (D+2) W S)
    (hd : Wires A desc) (hl : Len desc (3*W)) :
    Wires A (fun v => desc v ++ take W ((S v).main 0) ++ take W ((S v).main 1)) :=
  (hd.join (hs.peek 0 (by omega)) hl).join (hs.peek 1 (by omega))
    (hl.join (m:=W) (fun _ => take_length _))

theorem pc_cost (ho : Correct L op) (hd : Wires A desc) (hl : Len desc (3*W))
    (hs : Ready A P (D+2) W S) (cmd : Instruction) (i : ℕ) (hi : i < P) :
    Can O A (slotCost op.cost W)
      (fun v => decide ((move op W dir (desc v) (O v) (S v) cmd).pc = i)) := by
  have hconst (j : ℕ) : Can O A (slotCost op.cost W) (fun _ => decide (j = i)) :=
    (constant _).mono (by unfold slotCost; omega)
  cases cmd <;> simp only [move]
  all_goals try exact hconst _
  case halt => exact Bank.ready (hs.pc _ hi)
  case query j =>
    cases dir <;> exact hconst j
  case equal j k =>
    have hv := invoke (O:=O) op.eqs ho.eqs (hs.operands hd hl)
      (k:=3*W+W+W) (fun v => by simp [hl v,add_assoc])
    exact (jump (hv 0) j k i).mono (by unfold slotCost Ops.cost; omega)
  case read a e z o =>
    have h₀ := jump (O:=O) (n:=0) (Bank.ready (hs.bits a 0 (by omega) false)) o z i
    have h₁ := mux (n:=0) (Bank.ready (hs.bits a 0 (by omega) true)) h₀ (constant (decide (e=i)))
    have he : (fun v => decide ((if (S v).bits a 0 true then
          (if (S v).bits a 0 false then o else z) else e) = i)) =
        (fun v => if (S v).bits a 0 true then decide
          ((if (S v).bits a 0 false then o else z) = i) else decide (e=i)) := by
      funext v; cases (S v).bits a 0 true <;> simp
    rw [← he] at h₁
    exact h₁.mono (by unfold slotCost; omega)

theorem bits_cost (hs : Ready A P (D+2) W S) (cmd : Instruction)
    (a : Tape) (i : ℕ) (hi : i < D) (b : Bool) :
    Can O A (slotCost op.cost W)
      (fun v => (move op W dir (desc v) (O v) (S v) cmd).bits a i b) := by
  have h := Bank.ready (O:=O) (n:=slotCost op.cost W) (hs.bits a i (by omega) b)
  cases cmd <;> simp only [move] <;> try exact h
  case put t y j =>
    by_cases ht : a = t
    · subst t
      simp only [Function.update_self]
      cases i with
      | zero => exact (constant _).mono (m:=slotCost op.cost W) (by unfold slotCost; omega)
      | succ i => exact Bank.ready (hs.bits a i (by omega) b)
    simp only [Function.update_of_ne ht]
    exact h
  case read t e z o =>
    by_cases ht : a = t
    · subst t
      simp only [Function.update_self]
      exact Bank.ready (hs.bits a (i+1) (by omega) b)
    simp only [Function.update_of_ne ht]
    exact h
  case query j =>
    cases dir with
    | forward => exact h
    | reverse =>
      by_cases ht : a = 2
      · subst a
        simp only [Function.update_self]
        have hv := query (O:=O) W (hs.peek 0 (by omega)) (k:=W) (fun _ => take_length _)
        exact (binary_cost W i b hv).mono (by unfold slotCost; omega)
      simp only [Function.update_of_ne ht]
      exact h

#print axioms pc_cost
#print axioms bits_cost
end CDHDLog.Circuits.Compiler
