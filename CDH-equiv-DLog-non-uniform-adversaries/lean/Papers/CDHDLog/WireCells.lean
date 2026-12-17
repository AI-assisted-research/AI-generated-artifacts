import WireWords

/-! A bit-stack cell has two wires. The presence wire distinguishes a
zero bit from an exhausted stack. This matters when an oracle returns
a padded word but the simulated machine reads a canonical binary list. -/
noncomputable section
namespace CDHDLog.Circuits.Compiler
open scoped Classical

abbrev Cells := ℕ → Bool → Bool

def cells (s : Bits) : Cells := fun i b =>
  if b then decide (i < s.length) else s[i]?.getD false

def binary (w : ℕ) (s : Bits) : Cells := fun i b =>
  if b then (List.range w).any (fun j => decide (i ≤ j) && s[j]?.getD false)
  else s[i]?.getD false

def consCell (b : Bool) (x : Cells) : Cells
  | 0,t => if t then true else b
  | j+1,t => x j t

def popCell (x : Cells) : Cells := fun i => x (i+1)

theorem cells_cons (b : Bool) (s : Bits) : cells (b::s) = consCell b (cells s) := by
  funext i t
  cases i <;> cases t <;> simp [cells,consCell]

theorem cells_pop (s : Bits) : popCell (cells s) = cells s.tail := by
  cases s with
  | nil => funext i t; cases t <;> simp [cells,popCell]
  | cons b s => rw [cells_cons]; rfl

theorem binary_correct {n w : ℕ} (h : n < 2^w) :
    binary w (word w n) = cells n.bits := by
  funext i b
  cases b with
  | false =>
    change (word w n)[i]?.getD false = n.bits[i]?.getD false
    rw [bit_word h,Nat.testBit_eq_inth,List.getI_eq_getElem?_getD]
    rfl
  | true =>
    apply Bool.eq_iff_iff.mpr
    simp only [binary,cells,ite_true,List.any_eq_true,List.mem_range,Bool.and_eq_true,
      decide_eq_true_eq,Nat.size_eq_bits_len,Nat.lt_size,bit_word h]
    constructor
    · rintro ⟨j,_,hj,hb⟩
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) hj).trans (le_of_not_gt fun he =>
        Bool.false_ne_true ((Nat.testBit_eq_false_of_lt he).symm.trans hb))
    · intro hi
      have hn : n ≠ 0 := (lt_of_lt_of_le (by positivity : 0 < 2^i) hi).ne'
      exact ⟨n.log2,(Nat.log2_lt hn).mpr h,(Nat.le_log2 hn).mpr hi,Nat.testBit_log2 hn⟩

theorem output_word (w : ℕ) (s : Bits) :
    (List.range w).map (fun i => cells s i false) = word w (decode s) := by
  simp [word,bit_decode,cells]

variable {Ω : Type} {A : Bank Ω} {O : Oracle Ω} {n : ℕ} {u : Block Ω}

theorem binary_cost (w : ℕ) (i : ℕ) (b : Bool) (hu : BitsCost O A n u) :
    Can O A (w*(n+18)+n+3) (fun v => binary w (u v) i b) := by
  cases b with
  | false => exact (hu i).mono (by omega)
  | true =>
    let f := fun j v => decide (i ≤ j) && read u j v
    have hh (j : ℕ) (_ : j ∈ List.range w) : Can O A (3+n+6) (f j) :=
      band (constant _) (hu j)
    exact (any_bits _ f hh).mono (by rw [List.length_range,show 3+n+6+9=n+18 by omega]; omega)

#print axioms binary_correct
end CDHDLog.Circuits.Compiler
