import StackFlow

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5. Three-way dispatch on the head bit of a public binary word.
-/
noncomputable section
namespace CDHDLog.Machine.Public.Bits

def addr (f : Option Bool → Fragment) (i : ℕ) : Option Bool → ℕ
  | none => i+1
  | some false => i+1+(f none).width
  | some true => i+1+(f none).width+(f (some false)).width

def dispatch (r : Tape) (f : Option Bool → Fragment) : Fragment where
  width := (f none).width + (f (some false)).width + (f (some true)).width + 1
  emit i j :=
    .basic (.read r (addr f i none) (addr f i (some false)) (addr f i (some true))) ::
      (((f none).emit (addr f i none) j ++ (f (some false)).emit (addr f i (some false)) j) ++
       (f (some true)).emit (addr f i (some true)) j)
  sized _ _ := by simp only [List.length_cons,List.length_append,Fragment.sized]

variable {r : Tape} {f : Option Bool → Fragment} {x y : Stacks} {t : ℕ}

private theorem found {s : Schedule} {i j : ℕ} (h : Slice s i ((dispatch r f).emit i j))
    (o : Option Bool) : Slice s (addr f i o) ((f o).emit (addr f i o) j) := by
  match o with
  | none => exact h.tail.left.left
  | some false =>
    have hh := h.tail.left.right
    rw [Fragment.sized] at hh
    exact hh
  | some true =>
    have hh := h.tail.right
    rw [List.length_append,Fragment.sized,Fragment.sized,← Nat.add_assoc] at hh
    exact hh

def drop (x : Stacks) (i : Tape) := Function.update x i (x i).tail

theorem dispatch_ok (h : BitEffect (f (x r).head?) (drop x r) y t) :
    BitEffect (dispatch r f) x y (1+t) := by
  intro p hp P xs ys s i j hs out T D he
  rw [zero_add,add_assoc]
  have hr := h p P xs ys s _ _ (found hs _) out T D he
  rw [zero_add] at hr
  refine .basic hs.head ?_ hr
  simp only [basicStep,Frame.atPc,step,List.getElem?_cons_zero,Basic.emit,
    Bind.bind,Option.bind,pure,id_eq,drop]
  cases hx : x r with
  | nil =>
    have he : Function.update x r [] = x := hx ▸ Function.update_eq_self r x
    simp only [List.tail_nil,List.head?_nil,he]
  | cons b l => cases b <;> rfl

theorem dispatch_nil (hx : x r = []) (h : BitEffect (f none) x y t) :
    BitEffect (dispatch r f) x y (1+t) := by
  apply dispatch_ok
  rw [drop,hx,List.tail_nil,List.head?_nil]
  have he : Function.update x r [] = x := hx ▸ Function.update_eq_self r x
  rwa [he]

theorem dispatch_cons {b : Bool} {l : List Bool} (hx : x r = b::l)
    (h : BitEffect (f (some b)) (Function.update x r l) y t) :
    BitEffect (dispatch r f) x y (1+t) := by
  apply dispatch_ok
  rwa [drop,hx,List.tail_cons,List.head?_cons]

#print axioms dispatch_ok
end CDHDLog.Machine.Public.Bits
