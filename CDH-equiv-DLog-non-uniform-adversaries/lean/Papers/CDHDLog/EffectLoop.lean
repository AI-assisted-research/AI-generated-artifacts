import WordFold

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5. Lifting the public bit loops to arbitrary framed effects. Both time
and queries accumulate, even when hidden labels are updated in each step.
-/
noncomputable section
namespace CDHDLog.Machine.Public
open Bits Bits.Regs
variable {p : ℕ} [Fact p.Prime] {P : Presentation p}
    {r : Tape} {again : Bool → Bool} {body : Bool → Fragment}
    {s : Schedule} {i j : ℕ} {bit : Bool} {tail : List Bool}
    {out : List Bool} {T D t d u v : ℕ} {x y z : Frame P.G}

private theorem position_branch (h : Slice s i ((branch r again body).emit i j)) (b : Bool) :
    Slice s (arm body i b) ((body b).emit (arm body i b) (if again b then i else j)) := by
  cases b
  · exact h.tail.left
  · have hh := h.tail.right
    rw [Fragment.sized] at hh
    exact hh

private theorem enter (h : Slice s i ((branch r again body).emit i j))
    (hbit : x.bits r = bit :: tail)
    (hb : Effect P (body bit) {x with bits := Function.update x.bits r tail} y t d)
    (he : Exec P s out (if again bit then i else j) y T D) :
    Exec P s out i x (1+(t+T)) (d+D) := by
  have hh := hb s _ _ (position_branch h bit) out T D he
  refine .basic h.head ?_ hh
  simp only [basicStep,Frame.atPc,step,List.getElem?_cons_zero,Basic.emit,Bind.bind,Option.bind,
    pure,hbit,id_eq,arm]

theorem Effect.exit (hbit : x.bits r = bit :: tail) (hc : again bit = false)
    (hb : Effect P (body bit) {x with bits := Function.update x.bits r tail} y t d) :
    Effect P (branch r again body) x y (1+t) d := by
  intro s i j hs out T D he
  rw [add_assoc]
  apply enter hs hbit hb
  rwa [hc]

theorem Effect.repeat_step (hbit : x.bits r = bit :: tail) (hc : again bit = true)
    (hb : Effect P (body bit) {x with bits := Function.update x.bits r tail} y t d)
    (hr : Effect P (branch r again body) y z u v) :
    Effect P (branch r again body) x z (1+(t+u)) (d+v) := by
  intro s i j hs out T D he
  rw [add_assoc,add_assoc t,add_assoc d]
  apply enter hs hbit hb
  simp only [hc,ite_true]
  exact hr s i j hs out T D he

def Payload (P : Presentation p) := File × List P.G × List P.G

def Payload.place (a : Payload P) (u : File := []) : Frame P.G :=
  ⟨atRest (u ++ a.1),a.2.1,a.2.2⟩

theorem Effect.fold {α : Type} (R : α → Payload P) (f : α → Bool → α)
    (ok : ℕ → α → Prop) {body : Bool → Fragment} {C Q : ℕ}
    (iteration : ∀ (v : Bool) (x : α) (tail : Word), ok (tail.length+1) x →
      ok tail.length (f x v) ∧ Effect P (body v)
        ((R x).place [tail]) ((R (f x v)).place [tail]) C Q)
    (xs : Word) (x : α) (h : ok xs.length x) :
    Effect P (Regs.fold body) ((R x).place [xs.reverse]) ((R (xs.foldl f x)).place)
      (xs.length * (C+2)+3) (xs.length*Q) := by
  induction xs generalizing x with
  | nil =>
    simp only [List.length_nil,zero_mul,zero_add,List.foldl_nil,List.reverse_nil]
    apply Effect.exit (bit := false) (tail := encode (R x).1) (t := 2) rfl rfl
    simp only [Payload.place,atRest,set3]
    exact pass_ok _ _ p P _ _
  | cons v xs ih =>
    obtain ⟨hok,he⟩ := iteration v x xs.reverse (by rwa [List.length_reverse])
    rw [List.length_reverse] at hok
    have top (r : File) :
        encode ((v::xs).reverse::r) = true :: v :: encode (xs.reverse::r) := by
      simp [encode,store,tagged]
    rw [List.foldl_cons,List.length_cons,Nat.succ_mul,Nat.succ_mul,
      show xs.length*(C+2)+(C+2)+3 = 1+((1+C)+(xs.length*(C+2)+3)) by omega,
      add_comm (xs.length * Q)]
    apply Effect.repeat_step (bit := true) (tail := v::encode (xs.reverse::(R x).1))
      (t := 1+C) (top (R x).1) rfl _ (ih _ hok)
    simp only [Payload.place,atRest,set3,ite_true]
    apply Effect.exit (bit := v) (tail := encode (xs.reverse::(R x).1)) (t := C) rfl rfl
    rw [set3]
    exact he

#print axioms Effect.fold
end CDHDLog.Machine.Public
