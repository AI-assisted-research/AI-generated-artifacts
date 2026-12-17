import Oracle

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5. Structured reasoning about machine traces, time padding and program
relocation. Both the bit tapes and the group stacks retain their contents.
-/
noncomputable section
namespace CDHDLog.Machine

def relocate (k : ℕ) : Instruction → Instruction
  | .put i b j => .put i b (k+j)
  | .read i e z o => .read i (k+e) (k+z) (k+o)
  | .copy j => .copy (k+j)
  | .save j => .save (k+j)
  | .restore j => .restore (k+j)
  | .invert j => .invert (k+j)
  | .multiply j => .multiply (k+j)
  | .equal j l => .equal (k+j) (k+l)
  | .query j => .query (k+j)
  | .halt => .halt

def prepend (front code : Program) := front ++ code.map (relocate front.length)

def moved {G : Type} (k : ℕ) (s : State G) : State G := {s with pc := k+s.pc}

theorem fetch (front code : Program) (i : ℕ) :
    (prepend front code)[front.length+i]? = (code[i]?).map (relocate front.length) := by
  simp [prepend,List.getElem?_append_right]

variable {p : ℕ} (P : Presentation p)

theorem move_step (front code : Program) (s : State P.G) :
    step P .forward (prepend front code) (moved front.length s) =
      (step P .forward code s).map (moved front.length) := by
  unfold step
  simp only [moved,fetch]
  cases h : code[s.pc]? with
  | none => rfl
  | some cmd =>
    cases cmd <;> simp only [relocate,Option.map_some,Bind.bind,Option.bind] <;>
      try rfl
    all_goals split <;> try rfl
    all_goals split <;> rfl

theorem move_run (front code : Program) (s : State P.G) (t : ℕ) :
    run P .forward (prepend front code) (moved front.length s) t =
      (run P .forward code s t).map (moved front.length) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold run at *
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    cases (fun st : Option (State P.G) => st.bind (step P .forward code))^[t] (some s) with
    | none => rfl
    | some u => exact move_step P front code u

/-- Concatenation, with the time accounting explicit. -/
theorem seq_run {code : Program} {s u v : State P.G} {i j : ℕ}
    (h : run P .forward code s i = some u) (k : run P .forward code u j = some v) :
    run P .forward code s (i+j) = some v := by
  unfold run at *
  rw [add_comm, Function.iterate_add_apply, h, k]

theorem pad {code : Program} {s u : State P.G} {i j : ℕ}
    (h : run P .forward code s i = some u) (k : code[u.pc]? = some .halt) (hij : i ≤ j) :
    run P .forward code s j = some u := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hij
  apply seq_run P h
  unfold run
  apply Function.iterate_fixed
  change step P .forward code u = some u
  unfold step
  rw [k]
  rfl

/-- The suffix at position i. Used to verify code fragments under
arbitrary surrounding code, without enumerating previous instructions. -/
def At (code : Program) (i : ℕ) (frag : Program) :=
  ∃ tail, code.drop i = frag ++ tail

theorem At.head {code frag : Program} {cmd : Instruction} {i : ℕ}
    (h : At code i (cmd :: frag)) : code[i]? = some cmd := by
  obtain ⟨tail,ht⟩ := h
  simpa using congrArg List.head? ht

theorem At.tail {code frag : Program} {cmd : Instruction} {i : ℕ}
    (h : At code i (cmd :: frag)) : At code (i+1) frag := by
  obtain ⟨tail,ht⟩ := h
  refine ⟨tail,?_⟩
  rw [← List.drop_drop, ht]
  rfl

theorem At.left {code u v : Program} {i : ℕ}
    (h : At code i (u ++ v)) : At code i u := by
  obtain ⟨tail,ht⟩ := h
  exact ⟨v ++ tail, by rw [ht, List.append_assoc]⟩

theorem At.right {code u v : Program} {i : ℕ}
    (h : At code i (u ++ v)) : At code (i+u.length) v := by
  obtain ⟨tail,ht⟩ := h
  exact ⟨tail, by rw [← List.drop_drop, ht, List.append_assoc, List.drop_left]⟩

#print axioms move_run
end CDHDLog.Machine
