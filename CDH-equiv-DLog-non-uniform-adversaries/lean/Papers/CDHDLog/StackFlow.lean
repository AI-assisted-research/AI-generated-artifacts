import Fragments

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5. Public stack control. Writes, conditionals and consuming loops compile
to finite source fragments. Each rule counts actual read and write steps
and leaves both group stacks unchanged.
-/
noncomputable section
namespace CDHDLog.Machine.Public

abbrev Stacks := Tape → List Bool

def BitEffect (a : Fragment) (x y : Stacks) (t : ℕ) :=
  ∀ (p : ℕ) [Fact p.Prime] (P : Presentation p) (xs ys : List P.G),
    Effect P a ⟨x,xs,ys⟩ ⟨y,xs,ys⟩ t 0

variable {a b : Fragment} {x y z : Stacks} {t u : ℕ}

theorem BitEffect.seq (h : BitEffect a x y t) (k : BitEffect b y z u) :
    BitEffect (a.seq b) x z (t+u) :=
  by intro p hp P xs ys; exact (h p P xs ys).seq (k p P xs ys)

theorem BitEffect.mono (h : BitEffect a x y t) (ht : t ≤ u) : BitEffect a x y u :=
  by intro p hp P xs ys; exact (h p P xs ys).mono ht le_rfl

namespace Bits

def write (r : Tape) (b : Bool) : Fragment where
  width := 1
  emit _ j := [.basic (.put r b j)]
  sized _ _ := rfl

theorem write_ok (r : Tape) (b : Bool) (x : Stacks) :
    BitEffect (write r b) x (Function.update x r (b :: x r)) 1 := by
  intro p hp P xs ys s i j hs out T D he
  rw [zero_add]
  exact .basic hs.head rfl he

/-- An empty tape exits immediately. Otherwise the bit is consumed,
the matching body runs, and its repeat flag selects a back edge. -/
def branch (r : Tape) (again : Bool → Bool) (body : Bool → Fragment) : Fragment where
  width := (body false).width + (body true).width + 1
  emit i j :=
    let next := i+1+(body false).width
    .basic (.read r j (i+1) next) ::
      ((body false).emit (i+1) (if again false then i else j) ++
       (body true).emit next (if again true then i else j))
  sized _ _ := by simp only [List.length_cons,List.length_append,Fragment.sized]

variable {r : Tape} {again : Bool → Bool} {body : Bool → Fragment}

theorem empty (h : x r = []) : BitEffect (branch r again body) x x 1 := by
  intro p hp P xs ys s i j hs out T D he
  rw [zero_add]
  refine .basic hs.head ?_ he
  simp only [basicStep,Frame.atPc,step,List.getElem?_cons_zero,Basic.emit,
    Bind.bind,Option.bind,pure,h,id_eq]

def arm (body : Bool → Fragment) (i : ℕ) (b : Bool) :=
  if b then i+1+(body false).width else i+1

private theorem located {s : Schedule} {i j : ℕ}
    (h : Slice s i ((branch r again body).emit i j)) (b : Bool) :
    Slice s (arm body i b) ((body b).emit (arm body i b) (if again b then i else j)) := by
  cases b
  · exact h.tail.left
  · have hh := h.tail.right
    rw [Fragment.sized] at hh
    exact hh

variable {p : ℕ} [Fact p.Prime] {P : Presentation p} {s : Schedule}
    {i j : ℕ} {bit : Bool} {tail : List Bool} {out : List Bool} {T D : ℕ}
    {xs ys : List P.G}

private theorem enter (h : Slice s i ((branch r again body).emit i j))
    (hbit : x r = bit :: tail)
    (hb : BitEffect (body bit) (Function.update x r tail) y t)
    (he : Exec P s out (if again bit then i else j) ⟨y,xs,ys⟩ T D) :
    Exec P s out i ⟨x,xs,ys⟩ (1+(t+T)) D := by
  have hh := hb p P xs ys s _ _ (located h bit) out T D he
  rw [zero_add] at hh
  refine .basic h.head ?_ hh
  simp only [basicStep,Frame.atPc,step,List.getElem?_cons_zero,Basic.emit,Bind.bind,Option.bind,
    pure,hbit,id_eq,arm]

theorem exit (hbit : x r = bit :: tail) (hc : again bit = false)
    (hb : BitEffect (body bit) (Function.update x r tail) y t) :
    BitEffect (branch r again body) x y (1+t) := by
  intro p hp P xs ys s i j hs out T D he
  rw [zero_add,add_assoc]
  apply enter hs hbit hb
  rwa [hc]

theorem repeat_step (hbit : x r = bit :: tail) (hc : again bit = true)
    (hb : BitEffect (body bit) (Function.update x r tail) y t)
    (hr : BitEffect (branch r again body) y z u) :
    BitEffect (branch r again body) x z (1+(t+u)) := by
  intro p hp P xs ys s i j hs out T D he
  rw [zero_add,add_assoc,add_assoc]
  apply enter hs hbit hb
  simp only [hc,ite_true]
  simpa only [zero_add] using hr p P xs ys s i j hs out T D he

#print axioms repeat_step
end Bits
end CDHDLog.Machine.Public
