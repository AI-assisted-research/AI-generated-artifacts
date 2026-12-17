import SquareFlag

/-! Search all prescribed offsets from high to low. Overwriting the
accumulator on success implements the first ascending match. -/
noncomputable section
namespace CDHDLog.Machine.Public.Bits.Regs
open Implicit

variable {p : ℕ} [Fact p.Prime]

def tailChoice (h : ZMod p) (i : ℕ) :=
  (((List.range' i (ell p-i)).map fun j : ℕ => h+(j : ZMod p)).find?
    (fun z => decide (z ≠ 0 ∧ z^(p/2) ≠ 1))).getD 0

theorem choice_start (h : ZMod p) : tailChoice h (ell p) = 0 := by simp [tailChoice]
theorem choice_end (h : ZMod p) : tailChoice h 0 = nonsquare h := by
  simp only [tailChoice,nonsquare,Nat.sub_zero,List.range_eq_range']

theorem choice_step (hp : 2 < p) (h : ZMod p) {i : ℕ} (hi : i < ell p) :
    tailChoice h i = if p-1 = ((h+i)^(p/2)).val then h+i else tailChoice h (i+1) := by
  unfold tailChoice
  rw [show ell p-i = (ell p-(i+1))+1 by omega,List.range'_succ,List.map_cons,List.find?_cons]
  by_cases he : p-1 = ((h+i)^(p/2)).val
  · rw [decide_eq_true ((euler_accept hp _).mp he),ite_eq_left he]
    rfl
  · rw [decide_eq_false (mt (euler_accept hp _).mpr he),ite_eq_right he]

def offsetWord := ((((pick 0).seq decrement).seq (pick 3)).seq add).seq (modulo 3)

theorem offsetWord_ok (h z : ZMod p) (i : ℕ) (hi : (i+1).bits.length ≤ p.bits.length)
    (u : File) :
    let v := (i+1).bits::z.val.bits::h.val.bits::p.bits::u
    BitEffect offsetWord (atRest v) (atRest ((h+i).val.bits::v)) (5000*(p.bits.length+1)^2) := by
  have he := ((pick_ok [] (i+1).bits (z.val.bits::h.val.bits::p.bits::u)).seq
    (predecessor_ok (i+1) _)).seq (pick_ok [i.bits,(i+1).bits,z.val.bits] h.val.bits _)
  have ht := (he.seq (add_ok h.val i _)).seq
    (modulo_ok (h.val+i) p (Fact.out : p.Prime).pos [(i+1).bits,z.val.bits,h.val.bits] u)
  have hv : (h+i).val = (h.val+i)%p := by
    rw [← ZMod.val_natCast,Nat.cast_add,ZMod.natCast_zmod_val]
  dsimp only
  rw [hv]
  simp only [load] at ht
  apply ht.mono
  have := bits_mono h.val_lt.le
  have := bits_mono z.val_lt.le
  have := bits_mono (show i ≤ i+1 by omega)
  have := Adder.add_length h.val i
  have := Nat.pow_le_pow_left (show (h.val+i).bits.length+p.bits.length+1 ≤
    3*(p.bits.length+1) by omega) 2
  nlinarith

def chooseOffset := (offsetWord.seq eulerWords).seq (conditional (replace 1) erase)

theorem chooseOffset_ok (hp : 2 < p) (h : ZMod p) {i : ℕ} (hi : i < ell p) (u : File) :
    BitEffect chooseOffset
      (atRest ((i+1).bits::(tailChoice h (i+1)).val.bits::h.val.bits::p.bits::u))
      (atRest ((i+1).bits::(tailChoice h i).val.bits::h.val.bits::p.bits::u))
      (264000*(p.bits.length+1)^3) := by
  let z := tailChoice h (i+1)
  let x := h+i
  have hl : (i+1).bits.length ≤ p.bits.length := by
    rw [order_length hp]
    exact (length_bits _).trans hi
  have hc : BitEffect (if p-1=(x^(p/2)).val then replace 1 else erase)
      (atRest (x.val.bits::(i+1).bits::z.val.bits::h.val.bits::p.bits::u))
      (atRest ((i+1).bits::(tailChoice h i).val.bits::h.val.bits::p.bits::u))
      (60*(p.bits.length+1)) := by
    have := bits_mono x.val_lt.le
    have := bits_mono z.val_lt.le
    rw [choice_step hp h hi]
    split_ifs with he
    · have ht := replace_ok [(i+1).bits] z.val.bits x.val.bits (h.val.bits::p.bits::u)
      simp only [load] at ht
      exact ht.mono (by omega)
    · exact (erase_ok x.val.bits [] [] _).mono (by omega)
  have ht := ((offsetWord_ok h z i hl u).seq (eulerWords_ok hp x z h (i+1) hl u)).seq
    (conditional_ok _ _ _ hc)
  apply ht.mono
  have := bits_mono (Nat.sub_le p 1)
  have := bits_mono (x^(p/2)).val_lt.le
  have : p.bits.length+1 ≤ (p.bits.length+1)^3 := Nat.le_self_pow (by decide) _
  have := Nat.pow_le_pow_right (show 0<p.bits.length+1 by omega) (show 2≤3 by decide)
  omega

def searchOffset := insertZero.seq (countdown chooseOffset)

theorem searchOffset_ok (hp : 2 < p) (h : ZMod p) (u : File) :
    BitEffect searchOffset (atRest ((ell p).bits::h.val.bits::p.bits::u))
      (atRest ((nonsquare h).val.bits::h.val.bits::p.bits::u)) (265000*(ell p+1)^4) := by
  have ht := countdown_ok (fun i => (tailChoice h i).val.bits::h.val.bits::p.bits::u)
    (ell p) (264000*(p.bits.length+1)^3) (fun _ hi => chooseOffset_ok hp h hi u)
  rw [choice_start,choice_end,ZMod.val_zero,order_length hp] at ht
  apply ((insert_zero (ell p).bits _).seq ht).mono
  nlinarith [length_bits (ell p),Nat.zero_le (ell p^3),Nat.zero_le (ell p^4)]

#print axioms searchOffset_ok
end CDHDLog.Machine.Public.Bits.Regs
