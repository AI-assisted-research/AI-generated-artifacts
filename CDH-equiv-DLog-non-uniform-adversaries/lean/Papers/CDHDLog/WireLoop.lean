import WireOperands
import WireStep

/-! Instruction selection and time unrolling. Each layer inspects at
most two extra slots, so the input depth grows linearly with time. -/
noncomputable section
namespace CDHDLog.Circuits.Compiler
open Machine
open scoped Classical
variable {Ω : Type} {A : Bank Ω} {O : Oracle Ω} {n D W : ℕ} {S : Ω → Frame}
    {L : Level} {op : Ops} {desc : Block Ω} {dir : Direction} {code : Program}

theorem dispatch (l : List ℕ) (pc : Ω → ℕ) (f : ℕ → Signal Ω) (z : Signal Ω)
    (test : ∀ i ∈ l, A.has (fun v => decide (pc v = i)))
    (hf : ∀ i, Can O A n (f i)) (hz : Can O A n z) :
    Can O A (l.length*(n+12)+n) (fun v => if pc v ∈ l then f (pc v) v else z v) := by
  induction l with
  | nil => simpa
  | cons i l ih =>
    have hv := mux (n:=0) (Bank.ready (test i (by simp))) (hf i)
      (ih (fun j hj => test j (List.mem_cons_of_mem _ hj)))
    have he : (fun v => if pc v ∈ i::l then f (pc v) v else z v) =
        (fun v => if decide (pc v = i) then f i v else
          if pc v ∈ l then f (pc v) v else z v) := by
      funext v
      by_cases h : pc v = i <;> simp [h]
    rw [he]
    exact hv.mono (by rw [List.length_cons,add_mul,one_mul]; omega)

def price (c w p : ℕ) := p*(slotCost c w+12)+slotCost c w

theorem advance_cost (ho : Correct L op) (hd : Wires A desc) (hl : Len desc (3*W))
    (hs : Ready A code.length (D+2) W S) :
    Costed O A (price op.cost W code.length) code.length D W
      (fun v => advance op W dir code (desc v) (O v) (S v)) := by
  intro k
  let f := fun (cmd : Instruction) v => sample (move op W dir (desc v) (O v) (S v) cmd) k
  have hf (cmd : Instruction) : Can O A (slotCost op.cost W) (f cmd) := move_cost ho hd hl hs cmd k
  have hv := dispatch (List.range code.length) (fun v => (S v).pc)
    (fun i => f (code[i]?.getD .halt)) (f .halt)
    (fun i hi => hs.pc i (List.mem_range.mp hi)) (fun _ => hf _) (hf _)
  rw [List.length_range] at hv
  have he : (fun v => sample (advance op W dir code (desc v) (O v) (S v)) k) =
      fun v => if (S v).pc ∈ List.range code.length then f (code[(S v).pc]?.getD .halt) v
        else f .halt v := by
    funext v
    split
    · rfl
    · next h =>
      have hn := not_lt.mp (mt List.mem_range.mpr h)
      simp [advance,List.getElem?_eq_none hn,f]
  rw [he]
  exact hv

def loopCost (c p d w t : ℕ) := t*(ports p (d+2*t) w*price c w p)

theorem unroll (ho : Correct L op) (hd : Wires A desc) (hl : Len desc (3*W))
    (t : ℕ) (hs : Ready A code.length (D+2*t) W S) :
    ∃ B, Extend O A B (loopCost op.cost code.length D W t) ∧
      Ready B code.length D W (fun v => (advance op W dir code (desc v) (O v))^[t] (S v)) := by
  induction t generalizing S A with
  | zero => exact ⟨A,by simpa [loopCost] using (Extend.refl (O:=O) A),by simpa using hs⟩
  | succ t ih =>
    rw [Nat.mul_succ,← add_assoc] at hs
    obtain ⟨B,hB,e⟩ := (advance_cost (dir:=dir) (O:=O) ho hd hl hs).layer
    obtain ⟨C,hC,e'⟩ := ih (hd.weaken hB.le) e
    refine ⟨C,(hB.trans hC).mono ?_,?_⟩
    · unfold loopCost
      rw [Nat.succ_mul t,add_comm]
      apply Nat.add_le_add
      · unfold ports
        gcongr <;> omega
      unfold ports
      gcongr <;> omega
    simpa only [Function.iterate_succ_apply] using e'

variable {d : L.D} {q : Bits → Bits} {s : Frame} {t u : State (Label L d)}

theorem simulate (ho : Correct L op) (hv : correctOracle dir L d q)
    (hs : Matches L d s t) (k : ℕ)
    (he : run (semantic (L.p d) (L.prime d)) dir code t k = some u) :
    Matches L d ((advance op L.width dir code (L.desc d) q)^[k] s) u := by
  induction k generalizing u with
  | zero =>
    change some t = some u at he
    cases he
    exact hs
  | succ k ih =>
    unfold run at he
    rw [Function.iterate_succ_apply'] at he
    change (run (semantic _ _) dir code t k).bind _ = some u at he
    cases ha : run (semantic (L.p d) (L.prime d)) dir code t k with
    | none => rw [ha] at he; contradiction
    | some a =>
      rw [ha] at he
      rw [Function.iterate_succ_apply']
      exact advance_correct ho hv (ih ha) he

#print axioms simulate
#print axioms unroll
end CDHDLog.Circuits.Compiler
