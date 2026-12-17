import WireCalls

/-! Selection, fixed-word comparison and the bit interpretation of
unsigned little-endian words. -/
noncomputable section
namespace CDHDLog.Circuits.Compiler
open scoped Classical
variable {Ω ι : Type} {A : Bank Ω} {O : Oracle Ω} {n k : ℕ} {u v : Block Ω}

theorem Wires.split (h : Wires A (Compiler.join u v)) (hl : Len u k) : Wires A u ∧ Wires A v := by
  constructor
  · apply wires_of_len hl
    intro i hi
    have he : read (Compiler.join u v) i = read u i := by
      funext w
      exact congrArg (fun t : Option Bool => t.getD false)
        (List.getElem?_append_left (l₁:=u w) (l₂:=v w) (show i < (u w).length by rw [hl w]; exact hi))
    rw [← he]; exact h i
  · intro i
    have he : read (Compiler.join u v) (k+i) = read v i := by
      funext w
      simp only [read,Compiler.join,List.getElem?_append_right (show (u w).length ≤ k+i by
        rw [hl w]; omega),hl w,Nat.add_sub_cancel_left]
    rw [← he]; exact h _

theorem any_bits (s : List ι) (f : ι → Signal Ω) (h : ∀ i ∈ s, Can O A n (f i)) :
    Can O A (s.length*(n+9)+3) (fun w => s.any (fun i => f i w)) := by
  induction s with
  | nil => exact free
  | cons i s ih =>
    simp only [List.any_cons]
    exact (bor (h i (by simp)) (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))).mono
      (by rw [List.length_cons,add_mul,one_mul]; omega)

theorem all_bits (s : List ι) (f : ι → Signal Ω) (h : ∀ i ∈ s, Can O A n (f i)) :
    Can O A (s.length*(n+9)+3) (fun w => s.all (fun i => f i w)) := by
  induction s with
  | nil => simpa using (constant (A:=A) (O:=O) true)
  | cons i s ih =>
    simp only [List.all_cons]
    exact (band (h i (by simp)) (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))).mono
      (by rw [List.length_cons,add_mul,one_mul]; omega)

theorem equal_fixed (b : Bits) (hb : b.length = k) (hu : BitsCost O A n u) (hl : Len u k) :
    Can O A (k*(n+12)+3) (fun w => decide (u w = b)) := by
  let f := fun (i : ℕ) (w : Ω) => decide (read u i w = b[i]?.getD false)
  have he : (fun w => decide (u w = b)) = fun w => (List.range k).all (fun i => f i w) := by
    funext w
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,List.all_eq_true,List.mem_range,f]
    simp only [read]
    constructor
    · intro h i _; rw [h]
    · intro h
      apply List.ext_getElem ((hl w).trans hb.symm)
      intro i hi hj
      simpa [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] using
        h i (by rw [← hb]; exact hj)
  have hf (i : ℕ) (_ : i ∈ List.range k) : Can O A (n+3) (f i) := by
    unfold f
    cases b[i]?.getD false
    · simpa using inv (hu i)
    · simpa using (hu i).mono (Nat.le_add_right n 3)
  rw [he]
  simpa [add_assoc] using all_bits _ f hf

theorem bit_decode (s : Bits) (i : ℕ) : (decode s).testBit i = s[i]?.getD false := by
  induction s generalizing i with
  | nil => simp [decode]
  | cons b s ih =>
    change (Nat.bit b (decode s)).testBit i = _
    cases i with
    | zero => rw [Nat.testBit_bit_zero]; rfl
    | succ i => rw [Nat.testBit_bit_succ,ih]; rfl

theorem word_length (w n : ℕ) : (word w n).length = w := by simp [word]

theorem bit_word {w n : ℕ} (h : n < 2^w) (i : ℕ) :
    (word w n)[i]?.getD false = n.testBit i := by
  by_cases hi : i < w
  · simp [word,List.getElem?_eq_getElem (show i < (List.range w).length by simpa)]
  rw [List.getElem?_eq_none (by rw [word_length]; omega)]
  exact (Nat.testBit_eq_false_of_lt (h.trans_le (Nat.pow_le_pow_right (by decide) (not_lt.mp hi)))).symm

theorem decode_word {w n : ℕ} (h : n < 2^w) : decode (word w n) = n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [bit_decode,bit_word h]

#print axioms equal_fixed
end CDHDLog.Circuits.Compiler
