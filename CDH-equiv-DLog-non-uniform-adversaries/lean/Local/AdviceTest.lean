import MachineProof

/-! A finite, executable test of a proposed public word, using only
arithmetic modulo p. This simulation never receives an unknown label or
calls an oracle. Forward transitions follow Papers/CDHDLog/Oracle.lean.
Provisional local supplement by lean_coder. -/
namespace CDHDLog.Machine.Test
variable {p : ℕ}

def advance (code : Program) (s : State (ZMod p)) : Option (State (ZMod p)) := do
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
    return {s with pc := j, main := -x :: xs}
  | .multiply j =>
    let x :: y :: xs := s.main | none
    return {s with pc := j, main := (x+y) :: xs}
  | .equal j k =>
    let x :: y :: _ := s.main | none
    return {s with pc := if x = y then j else k}
  | .query j =>
    let x :: y :: xs := s.main | none
    return {s with pc := j, main := x*y :: xs, queries := s.queries + 1}
  | .halt => return s

def simulate (code : Program) (x : ZMod p) (σ : List Bool) (t : ℕ) :=
  (fun s : Option (State (ZMod p)) => s.bind (advance code))^[t]
    (some {bits := inputs p σ, main := [1,x]})

def test (code : Program) (σ : List Bool) (t d : ℕ) (x : ZMod p) : Bool :=
  match simulate code x σ t with
  | some s => match code[s.pc]? with
    | some .halt => decide (s.queries ≤ d ∧ s.bits 3 = x.val.bits)
    | _ => false
  | none => false

def verify (p : ℕ) (code : Program) (t d : ℕ) (σ : List Bool) :=
  (List.range p).all fun n => test code σ t d (n : ZMod p)

variable [Fact p.Prime] (P : Presentation p)
noncomputable def labelState (s : State (ZMod p)) : State P.G :=
  ⟨s.pc,s.bits,s.main.map P.label,s.aux.map P.label,s.queries⟩

theorem advance_eq (code : Program) (s : State (ZMod p)) :
    step P .forward code (labelState P s) = (advance code s).map (labelState P) := by
  simp only [step,advance,labelState]
  cases code[s.pc]? with
  | none => rfl
  | some cmd =>
    cases cmd with
    | read i e z o => simp only [Bind.bind,Option.bind]; cases s.bits i <;> rfl
    | restore => cases s.aux <;> rfl
    | invert => cases s.main <;> simp [Implicit.neg,labelState]
    | copy | save => cases s.main <;> rfl
    | equal | query | multiply =>
      cases s.main with
      | nil => rfl
      | cons x xs => cases xs <;> simp [Implicit.add,labelState]
    | _ => rfl

theorem simulate_eq (code : Program) (x : ZMod p) (σ : List Bool) (t : ℕ) :
    run P .forward code (initial P x σ) t =
      (simulate code x σ t).map (labelState P) := by
  induction t with
  | zero =>
    have h : P.label 1 = P.g := by
      let := P.group
      rw [P.power,ZMod.val_one,pow_one]
    simp [run,initial,simulate,labelState,h]
  | succ t ih =>
    simp only [run,simulate,Function.iterate_succ_apply']
    change (run P .forward code (initial P x σ) t).bind (step P .forward code) =
      ((simulate code x σ t).bind (advance code)).map (labelState P)
    rw [ih]
    cases simulate code x σ t with
    | none => rfl
    | some s => exact advance_eq P code s

theorem test_iff (code : Program) (σ : List Bool) (t d : ℕ) (x : ZMod p) :
    test code σ t d x = true ↔ solvesLog P code x σ t d := by
  change _ ↔ ∃ s, run P .forward code (initial P x σ) t = some s ∧ _
  rw [simulate_eq]
  unfold test
  cases simulate code x σ t with
  | none => simp
  | some s =>
    simp only [Option.map_some,Option.some.injEq,exists_eq_left',labelState]
    cases code[s.pc]? with
    | none => simp
    | some i => cases i <;> simp

theorem verify_iff (code : Program) (σ : List Bool) (t d : ℕ) :
    verify p code t d σ = true ↔ ∀ x : ZMod p, solvesLog P code x σ t d := by
  simp only [verify,List.all_eq_true,List.mem_range]
  constructor
  · intro h x
    apply (test_iff P ..).mp
    simpa only [ZMod.natCast_zmod_val] using h x.val (ZMod.val_lt x)
  · exact fun h n _ => (test_iff P ..).mpr (h _)

#print axioms verify_iff
end CDHDLog.Machine.Test
