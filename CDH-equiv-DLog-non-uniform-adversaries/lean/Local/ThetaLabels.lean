import ThetaParity

/-! Six labels for the odd half-periods, with the five nonzero ones in
Frobenius order. Their unordered pairs index the nonzero half-periods. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

abbrev Five := ZMod 5
abbrev Label := Option Five
def slot (i : Five) : T2 :=
  ![((1,1),(0,0)), ((0,0),(1,1)), ((1,1),(1,0)), ((1,0),(1,0)), ((1,0),(1,1))]
    (show Fin 5 from i)

def mark : Label → T2
  | none => 0
  | some i => slot i

def edge (i j : Label) := mark i + mark j

@[simp] theorem mark_none : mark none = 0 := rfl
@[simp] theorem mark_some (i : Five) : mark (some i) = slot i := rfl
@[simp] theorem edge_none (i : Label) : edge none i = mark i := zero_add _
@[simp] theorem edge_none' (i : Label) : edge i none = mark i := add_zero _
@[simp] theorem edge_self (i : Label) : edge i i = 0 := CharTwo.add_self_eq_zero _
theorem edge_swap (i j : Label) : edge i j = edge j i := add_comm _ _

@[simp] theorem rot_slot : ∀ i, rot (slot i) = slot (i+1) := by decide
theorem mark_inj : Function.Injective mark :=
  fun i j => (by decide : ∀ i j, mark i = mark j → i = j) i j
theorem slot_inj : Function.Injective slot :=
  fun _ _ h => Option.some.inj (mark_inj h)
theorem slot_ne : ∀ i, slot i ≠ 0 := by decide
@[simp] theorem mark_color : ∀ i, color (mark i) = 0 := by decide
@[simp] theorem slot_color (i : Five) : color (slot i) = 0 := mark_color (some i)
theorem odd_labels : ∀ t, color t = 0 → ∃ i, t = mark i := by decide
theorem edge_labels : ∀ t : T2, t ≠ 0 → ∃ i j, i ≠ j ∧ t = edge i j := by decide
theorem edge_zero : ∀ i j, edge i j = 0 ↔ i = j := by decide

theorem edge_incidence : ∀ i j k, i ≠ j →
    (color (mark k + edge i j) = 1 ↔ k ≠ i ∧ k ≠ j) := by decide

theorem edge_color : ∀ i j, i ≠ j →
    (color (edge i j) = 1 ↔ i ≠ none ∧ j ≠ none) := by
  intro i j h
  simpa [ne_comm] using edge_incidence i j none h

theorem slot_pair {i j : Five} (h : i ≠ j) : color (slot i+slot j) = 1 :=
  (edge_color (some i) (some j) (mt Option.some.inj h)).mpr ⟨by simp,by simp⟩

abbrev EvenSet := {t : T2 // color t = 1}

theorem even_card : Fintype.card EvenSet = 10 := by decide

theorem other_label : ∀ i j k l : Label, ∃ t, t ≠ i ∧ t ≠ j ∧ t ≠ k ∧ t ≠ l := by decide

#print axioms edge_incidence
end CDHDLog.HyperII.Series
