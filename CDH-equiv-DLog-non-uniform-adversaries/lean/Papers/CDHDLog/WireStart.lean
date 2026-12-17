import WireInput

/-! Initial and output wiring for both directions of the reduction. -/
noncomputable section
namespace CDHDLog.Circuits.Compiler
open Machine
open scoped Classical
variable {L : Level} {dir : Direction} {P D : ℕ}

namespace Request
def start (σ : ℕ → Bits) (r : Request L dir) : Frame where
  pc := 0
  bits i := cells (inputs r.order (σ r.order) i)
  main := match dir with
    | .forward => push (L.generator r.d) (push r.x (fun _ => []))
    | .reverse => push r.x (push r.y (push (L.generator r.d) (fun _ => [])))
  aux _ := []

def initial (σ : ℕ → Bits) (r : Request L dir) : State (Label L r.d) where
  bits := inputs r.order (σ r.order)
  main := match dir with
    | .forward => [Multiplicative.ofAdd 1,Multiplicative.ofAdd r.a]
    | .reverse => [Multiplicative.ofAdd r.a,Multiplicative.ofAdd r.b,Multiplicative.ofAdd 1]

theorem start_ok (σ : ℕ → Bits) (r : Request L dir) :
    Matches L r.d (start σ r) (initial σ r) := by
  refine ⟨rfl,rfl,?_,trivial⟩
  cases dir with
  | forward => exact ⟨L.gen _,r.hx,trivial⟩
  | reverse => exact ⟨r.hx,r.hy,L.gen _,trivial⟩

theorem main_ready (σ : ℕ → Bits) (i : ℕ) :
    Wires (input L dir) (fun r => (start σ r).main i) := by
  have empty : Wires (input L dir) (fun _ => []) := by
    exact wires_of_len (k:=0) (fun _ => rfl) (by simp)
  cases dir with
  | forward =>
    match i with
    | 0 => exact order_gen.2
    | 1 => exact parts.2.1
    | _+2 => exact empty
  | reverse =>
    match i with
    | 0 => exact parts.2.1
    | 1 => exact parts.2.2 rfl
    | 2 => exact order_gen.2
    | _+3 => exact empty

theorem start_cost (σ : ℕ → Bits) :
    Costed (@q L dir) (input L dir) (orderCost (Finset.univ.image L.p).card L.width)
      P D L.width (start σ) := by
  apply Costed.mk
  · intro i _
    exact (constant (decide (0=i))).mono (m:=orderCost (Finset.univ.image L.p).card L.width)
      (by unfold orderCost; omega)
  · intro a i _ b
    exact lookup (fun z => cells (inputs z (σ z) a) i b)
  · intro i _ j _
    exact Bank.ready (main_ready σ i j)
  · intro i _ j _
    have he : read (fun r : Request L dir => (start σ r).aux i) j = fun _ => false := by
      funext r; simp [read,start]
    rw [he]; exact free
end Request

def answer (w : ℕ) (dir : Direction) (s : Frame) : Bits :=
  match dir with
  | .forward => (List.range w).map (fun i => s.bits 3 i false)
  | .reverse => take w (s.main 0)

theorem answer_length (w : ℕ) (dir : Direction) (s : Frame) :
    (answer w dir s).length = w := by cases dir <;> simp [answer]

theorem output_ready {Ω : Type} {A : Bank Ω} {S : Ω → Frame} {W : ℕ}
    (hs : Ready A P (W+1) W S) : Wires A (fun v => answer W dir (S v)) := by
  cases dir with
  | reverse => exact hs.peek 0 (by omega)
  | forward =>
    refine wires_of_len (k:=W) (fun _ => answer_length ..) ?_
    intro i hi
    have he : read (fun v => answer W .forward (S v)) i = fun v => (S v).bits 3 i false := by
      funext v
      simp [read,answer,List.getElem?_eq_getElem (show i < (List.range W).length by simpa)]
    rw [he]
    exact hs.bits _ _ (by omega) _

#print axioms Request.start_cost
#print axioms output_ready
end CDHDLog.Circuits.Compiler
