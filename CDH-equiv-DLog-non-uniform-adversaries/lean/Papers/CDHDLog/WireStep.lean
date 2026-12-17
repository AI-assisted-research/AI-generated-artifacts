import WireFrame

/-! Correctness of the concrete transition on arbitrary valid label
representations. Unused slices do not impose oracle hypotheses. -/
noncomputable section
namespace CDHDLog.Circuits.Compiler
open Machine
variable {L : Level} {d : L.D} {op : Ops} {dir : Direction} {code : Program}
    {O : Bits → Bits} {s : Frame} {t u : State (Label L d)}

theorem exact_label {a : ZMod (L.p d)} {x : Bits} (h : L.repr d a x) : take L.width x = x :=
  take_exact (L.length d a x h)

theorem updated (i : Tape) (b : Bits) (x : Tape → Bits) :
    Function.update (fun j => cells (x j)) i (cells b) =
    fun j => cells (Function.update x i b j) := by
  funext j
  by_cases hj : j = i <;> simp [hj]

set_option maxHeartbeats 800000 in
theorem advance_correct (ho : Correct L op) (hv : correctOracle dir L d O)
    (hs : Matches L d s t)
    (he : step (semantic (L.p d) (L.prime d)) dir code t = some u) :
    Matches L d (advance op L.width dir code (L.desc d) O s) u := by
  obtain ⟨pc,bits,main,aux,q⟩ := t
  obtain ⟨hp,hb,hm,ha⟩ := hs
  dsimp only at hp hb hm ha
  unfold advance
  rw [hp]
  cases hc : code[pc]? with
  | none => simp [step,hc] at he
  | some a =>
    simp only [Option.getD_some]
    cases a with
    | put i b j =>
      simp [step,hc] at he
      injection he with he'; subst u
      refine ⟨rfl,?_,hm,ha⟩
      simp only [move,hb,← cells_cons,updated]
    | read i e z o =>
      cases hr : bits i with
      | nil =>
        simp [step,hc,hr] at he
        injection he with he'; subst u
        refine ⟨by simp [move,hb,hr,cells],?_,hm,ha⟩
        simp only [move,hb,cells_pop]
        have h : (bits i).tail = bits i := by rw [hr]; rfl
        rw [h]
        exact Function.update_eq_self _ _
      | cons b bs =>
        simp [step,hc,hr] at he
        injection he with he'; subst u
        refine ⟨by simp [move,hb,hr,cells],?_,hm,ha⟩
        simp only [move,hb,cells_pop,hr,List.tail_cons,updated]
    | copy j =>
      cases main with
      | nil => simp [step,hc] at he
      | cons x xs =>
        simp [step,hc] at he; injection he with he'; subst u
        exact ⟨rfl,hb,hm.push (by rw [Stack] at hm; exact hm.1),ha⟩
    | save j =>
      cases main with
      | nil => simp [step,hc] at he
      | cons x xs =>
        simp [step,hc] at he; injection he with he'; subst u
        rw [Stack] at hm
        exact ⟨rfl,hb,hm.2,ha.push hm.1⟩
    | restore j =>
      cases aux with
      | nil => simp [step,hc] at he
      | cons x xs =>
        simp [step,hc] at he; injection he with he'; subst u
        rw [Stack] at ha
        exact ⟨rfl,hb,hm.push ha.1,ha.2⟩
    | invert j =>
      cases main with
      | nil => simp [step,hc] at he
      | cons x xs =>
        simp [step,hc] at he; injection he with he'; subst u
        rw [Stack] at hm
        refine ⟨rfl,hb,?_,ha⟩
        simp only [move,exact_label hm.1]
        exact hm.2.push (ho.ok _ _ _ _ _ hm.1 hm.1).2.1
    | multiply j =>
      match main with
      | [] | [_] => simp [step,hc] at he
      | x::y::xs =>
        simp [step,hc] at he; injection he with he'; subst u
        rw [Stack,Stack] at hm
        refine ⟨rfl,hb,?_,ha⟩
        simp only [move,exact_label hm.1,show take L.width (s.main 1) = _ from exact_label hm.2.1]
        exact hm.2.2.push (ho.ok _ _ _ _ _ hm.1 hm.2.1).1
    | equal j k =>
      match main with
      | [] | [_] => simp [step,hc] at he
      | x::y::xs =>
        simp [step,hc] at he; injection he with he'; subst u
        refine ⟨?_,hb,hm,ha⟩
        rw [Stack,Stack] at hm
        simp only [move,exact_label hm.1,show take L.width (s.main 1) = _ from exact_label hm.2.1]
        have heq := (ho.ok _ _ _ _ _ hm.1 hm.2.1).2.2
        change op.eqs.run (L.desc d ++ s.main 0 ++ s.main 1) = _ at heq
        rw [heq]; simp; split_ifs <;> first | rfl | contradiction
    | query j =>
      cases dir with
      | forward =>
        match main with
        | [] | [_] => simp [step,hc] at he
        | x::y::xs =>
          simp [step,hc] at he; injection he with he'; subst u
          rw [Stack,Stack] at hm
          refine ⟨rfl,hb,?_,ha⟩
          have hr := (show cdh L d O from hv) _ _ _ _ hm.1 hm.2.1
          simp only [move,exact_label hm.1,show take L.width (s.main 1) = _ from exact_label hm.2.1]
          rw [show take L.width (O (s.main 0 ++ s.main 1)) = _ from exact_label hr]
          exact hm.2.2.push hr
      | reverse =>
        cases main with
        | nil => simp [step,hc] at he
        | cons x xs =>
          simp [step,hc] at he; injection he with he'; subst u
          rw [Stack] at hm
          refine ⟨rfl,?_,hm.2,ha⟩
          have : NeZero (L.p d) := ⟨(L.prime d).ne_zero⟩
          have hx := (Multiplicative.toAdd x).val_lt.trans (L.fits d)
          simp only [move,hb,exact_label hm.1,(show dlog L d O from hv) _ _ hm.1,
            Level.residue,take_exact (word_length _ _),binary_correct hx,updated]
          rfl
    | halt =>
      simp [step,hc] at he; injection he with he'; subst u
      exact ⟨hp,hb,hm,ha⟩

#print axioms advance_correct
end CDHDLog.Circuits.Compiler
