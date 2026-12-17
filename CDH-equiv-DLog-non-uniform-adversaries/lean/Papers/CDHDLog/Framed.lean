import EffectLoop

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5. After a hidden loop the old main-stack registers are no longer used.
A framed continuation works for every such unused tail. Visible registers,
the auxiliary stack and all bit words remain fully specified.
-/
noncomputable section
namespace CDHDLog.Machine.Public
open Bits Bits.Regs
variable {p : ℕ} [Fact p.Prime] (P : Presentation p)

def Frame.extend {G : Type} (x : Frame G) (tail : List G) : Frame G :=
  {x with main := x.main ++ tail}

def Framed (a : Fragment) (x y : Frame P.G) (t d : ℕ) :=
  ∀ (s : Schedule) (i j : ℕ), Slice s i (a.emit i j) →
    ∀ out t' d', (∀ tail, Exec P s out j (y.extend tail) t' d') →
      ∀ tail, Exec P s out i (x.extend tail) (t+t') (d+d')

variable {P} {a b : Fragment} {x y z : Frame P.G} {t d t' d' : ℕ}

theorem Framed.of_effect
    (h : ∀ tail, Effect P a (x.extend tail) (y.extend tail) t d) : Framed P a x y t d :=
  fun s i j hs out T D he tail => h tail s i j hs out T D (he tail)

theorem Framed.bit {u v : Stacks} (h : BitEffect a u v t) (xs ys : List P.G) :
    Framed P a ⟨u,xs,ys⟩ ⟨v,xs,ys⟩ t 0 :=
  Framed.of_effect fun tail => h p P (xs++tail) ys

theorem Framed.seq (h : Framed P a x y t d) (k : Framed P b y z t' d') :
    Framed P (a.seq b) x z (t+t') (d+d') := by
  intro s i j hs out T D he tail
  rw [add_assoc,add_assoc d]
  have hr := hs.right
  rw [a.sized] at hr
  exact h s _ _ hs.left out _ _ (k s _ _ hr out T D he) tail

theorem Framed.mono (h : Framed P a x y t d) (ht : t ≤ t') (hd : d ≤ d') :
    Framed P a x y t' d' := by
  intro s i j hs out T D he tail
  exact (h s i j hs out T D he tail).weaken (Nat.add_le_add_right ht T) (Nat.add_le_add_right hd D)

theorem Framed.close (h : Framed P a x y t d) :
    Exec P a.close (y.bits 3) 0 x t d := by
  have hh : a.close[a.width]? = some .halt := by
    rw [Fragment.close,List.getElem?_append_right (by rw [a.sized]),a.sized,Nat.sub_self]
    rfl
  have he := h a.close 0 a.width ⟨[.halt],rfl⟩ _ 0 0
    (fun _ => .halt hh (show (y.extend _).bits 3 = y.bits 3 from rfl)) []
  simpa only [Frame.extend,List.append_nil,Nat.add_zero] using he

variable {r : Tape} {again : Bool → Bool} {body : Bool → Fragment}
    {s : Schedule} {i j : ℕ} {bit : Bool} {rest : List Bool}
    {out : List Bool} {T D u v : ℕ}

private theorem position_branch (h : Slice s i ((branch r again body).emit i j)) (b : Bool) :
    Slice s (arm body i b) ((body b).emit (arm body i b) (if again b then i else j)) := by
  cases b
  · exact h.tail.left
  · have hh := h.tail.right
    rw [Fragment.sized] at hh
    exact hh

private theorem enter (h : Slice s i ((branch r again body).emit i j))
    (hbit : x.bits r = bit :: rest)
    (hb : Framed P (body bit) {x with bits := Function.update x.bits r rest} y t d)
    (he : ∀ ys, Exec P s out (if again bit then i else j) (y.extend ys) T D) (xs : List P.G) :
    Exec P s out i (x.extend xs) (1+(t+T)) (d+D) := by
  have hh := hb s _ _ (position_branch h bit) out T D he xs
  refine .basic h.head ?_ hh
  simp only [basicStep,Frame.atPc,Frame.extend,step,List.getElem?_cons_zero,Basic.emit,
    Bind.bind,Option.bind,pure,hbit,id_eq,arm]

theorem Framed.exit (hbit : x.bits r = bit :: rest) (hc : again bit = false)
    (hb : Framed P (body bit) {x with bits := Function.update x.bits r rest} y t d) :
    Framed P (branch r again body) x y (1+t) d := by
  intro s i j hs out T D he tail
  rw [add_assoc]
  apply enter hs hbit hb _ tail
  rwa [hc]

theorem Framed.repeat_step (hbit : x.bits r = bit :: rest) (hc : again bit = true)
    (hb : Framed P (body bit) {x with bits := Function.update x.bits r rest} y t d)
    (hr : Framed P (branch r again body) y z u v) :
    Framed P (branch r again body) x z (1+(t+u)) (d+v) := by
  intro s i j hs out T D he tail
  rw [add_assoc,add_assoc t,add_assoc d]
  apply enter hs hbit hb _ tail
  simp only [hc,ite_true]
  exact hr s i j hs out T D he

#print axioms Framed.close
#print axioms Framed.repeat_step
end CDHDLog.Machine.Public
