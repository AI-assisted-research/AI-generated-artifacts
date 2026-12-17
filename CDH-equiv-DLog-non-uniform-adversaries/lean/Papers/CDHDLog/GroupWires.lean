import WireSubstitute
import WireWords
import Transfer

/-! Shared-wire arithmetic for the common-tape reduction in §6.
Scenarios in one bucket have the same prime. Each scenario may have
its own public description and its own canonical group encoding. -/
noncomputable section
namespace CDHDLog.Circuits.Compiler
open scoped Classical
variable {Ω : Type} {A B : Bank Ω} {t u : ℕ} {x y : Block Ω}

def Build (A : Bank Ω) (t : ℕ) (x : Block Ω) : Prop :=
  ∃ B, Extend silence A B t ∧ Wires B x

theorem Build.mono (h : Build A t x) (ht : t ≤ u) : Build A u x := by
  obtain ⟨B,hB,hx⟩ := h
  exact ⟨B,hB.mono ht,hx⟩

theorem Build.bind (h : Build A t x)
    (k : ∀ B, A ≤ B → Wires B x → Build B u y) : Build A (t+u) y := by
  obtain ⟨B,hB,hx⟩ := h
  obtain ⟨C,hC,hy⟩ := k B hB.le hx
  exact ⟨C,hB.trans hC,hy⟩

theorem Build.then_do (h : Extend silence A B t) (k : Build B u y) : Build A (t+u) y := by
  obtain ⟨C,hC,hy⟩ := k
  exact ⟨C,h.trans hC,hy⟩

theorem Wires.built (h : Wires A x) : Build A t x :=
  ⟨A,(Extend.refl A).mono (Nat.zero_le _),h⟩

theorem select_block {s : Signal Ω} {l : ℕ} (h : Can silence A t s)
    (hx : Wires A x) (hy : Wires A y) (lx : Len x l) (ly : Len y l) :
    Build A (t+l*12) (fun w => if s w then x w else y w) := by
  obtain ⟨B,hB,hs⟩ := h A le_rfl
  have hw : BitsCost silence B 12 (fun w => if s w then x w else y w) := by
    intro i
    have hh := mux (O:=silence) (n:=0) (m:=0) (k:=0) (Bank.ready hs)
      (Bank.ready (hx.weaken hB.le i)) (Bank.ready (hy.weaken hB.le i))
    have he : read (fun w => if s w then x w else y w) i =
        fun w => if s w then read x i w else read y i w := by
      funext w
      simp only [read]
      split <;> rfl
    rw [he]; exact hh
  have hl : Len (fun w => if s w then x w else y w) l := by
    intro w
    simp only; split <;> first | exact lx w | exact ly w
  exact Build.then_do hB (hw.gather hl le_rfl)

structure GroupOps (Ω : Type) (p l n : ℕ) where
  pub : Block Ω
  encode : Ω → ZMod p → Bits
  width : ∀ w x, (encode w x).length = l
  injective : ∀ w, Function.Injective (encode w)
  fits : p < 2 ^ l
  generator : ∀ A, Wires A pub → Wires A (fun w => encode w 1)
  mul : ∀ A, Wires A pub → ∀ x y : Ω → ZMod p, Wires A (fun w => encode w (x w)) →
    Wires A (fun w => encode w (y w)) → Build A n (fun w => encode w (x w + y w))
  inv : ∀ A, Wires A pub → ∀ x : Ω → ZMod p, Wires A (fun w => encode w (x w)) →
    Build A n (fun w => encode w (-x w))
  eq : ∀ A, Wires A pub → ∀ x y : Ω → ZMod p, Wires A (fun w => encode w (x w)) →
    Wires A (fun w => encode w (y w)) → Can silence A n (fun w => decide (x w = y w))

namespace GroupOps
variable {p l n : ℕ} (G : GroupOps Ω p l n)

def val (x : Ω → ZMod p) : Block Ω := fun w => G.encode w (x w)

theorem len (x : Ω → ZMod p) : Len (G.val x) l := fun w => G.width w _

variable {x y : Ω → ZMod p}
theorem subtract (hz : Wires A G.pub) (hx : Wires A (G.val x)) (hy : Wires A (G.val y)) :
    Build A (n+n) (G.val (fun w => x w - y w)) := by
  apply (G.inv A hz y hy).bind
  intro B hB h
  simp only [sub_eq_add_neg]
  exact G.mul B (hz.weaken hB) x (fun w => -y w) (hx.weaken hB) h

theorem zero (hz : Wires A G.pub) : Build A (n+n) (G.val (fun _ => 0)) := by
  simpa only [sub_self] using G.subtract (x:=fun _ => 1) (y:=fun _ => 1) hz
    (G.generator A hz) (G.generator A hz)

theorem choose {s : Signal Ω} (h : Can silence A t s)
    (hx : Wires A (G.val x)) (hy : Wires A (G.val y)) :
    Build A (t+l*12) (G.val (fun w => if s w then x w else y w)) := by
  convert select_block h hx hy (G.len _) (G.len _) using 1
  funext w
  simp only [val]
  split <;> rfl

end GroupOps
end CDHDLog.Circuits.Compiler
