import Addition

/-! Public bit fragments for subtraction. Normalize a reversed bit word,
discarding the zero prefix before moving significant bits back. -/
noncomputable section
namespace CDHDLog.Machine.Public.Bits

def clearTape (i : Tape) := branch i (fun _ => true) (fun _ => pass i)

theorem clearTape_ok (x : Stacks) (i : Tape) (a : List Bool) :
    BitEffect (clearTape i) (Function.update x i a) (Function.update x i []) (3*a.length+1) := by
  induction a with
  | nil => exact empty (Function.update_self _ _ _)
  | cons b a ih =>
    rw [List.length_cons,show 3*(a.length+1)+1 = 1 + (2+(3*a.length+1)) by omega]
    apply repeat_step (Function.update_self _ _ _) rfl _ ih
    rw [Function.update_idem]
    exact pass_ok _ _

namespace Subtractor

def prepend : List Bool → ℕ → ℕ
  | [], n => n
  | x::xs, n => prepend xs (Nat.bit x n)

theorem prepend_pos (a : List Bool) {n : ℕ} (h : 0 < n) :
    (prepend a n).bits = a.reverse ++ n.bits := by
  induction a generalizing n with
  | nil => simp [prepend]
  | cons x a ih =>
    have hp : 0 < Nat.bit x n := by rw [Nat.bit_val]; omega
    rw [prepend,ih hp,Nat.bits_append_bit n x (by omega),List.reverse_cons,List.append_assoc,
      List.singleton_append]

def trim := branch 2 (!·) (fun x => if x then (write 1 true).seq (move 2 1) else pass 2)

theorem trim_ok (a tail : List Bool) :
    BitEffect trim (words [] [] a tail) (words [] (prepend a 0).bits [] tail) (3*a.length+1) := by
  induction a with
  | nil => exact empty rfl
  | cons x a ih =>
    rw [List.length_cons,prepend]
    cases x
    · rw [show 3*(a.length+1)+1 = 1 + (2+(3*a.length+1)) by omega]
      apply repeat_step (bit := false) (tail := a) rfl rfl _ ih
      rw [set2]
      exact pass_ok _ _
    · apply BitEffect.mono (t := 1 + (1+(2*a.length+1))) _ (by omega)
      apply exit (bit := true) (tail := a) rfl rfl
      rw [set2,prepend_pos a (show 0 < Nat.bit true 0 by decide)]
      have hw := write_ok 1 true (words [] [] a tail)
      rw [set1] at hw
      have hh := reverse_into (i:=2) (j:=1) (by decide) (words [] [] [] tail) a [true]
      rw [pair,set2,set1,pair,set2,set1] at hh
      exact hw.seq hh

def fail := ((clearTape 0).seq (clearTape 2)).seq (write 2 false)

theorem fail_ok (a c tail : List Bool) :
    BitEffect fail (words a [] c tail) (words [] [] [false] tail)
      (3*a.length + 3*c.length + 3) := by
  have ha := clearTape_ok (words [] [] c tail) 0 a
  rw [set0,set0] at ha
  have hc := clearTape_ok (words [] [] [] tail) 2 c
  rw [set2,set2] at hc
  have hw := write_ok 2 false (words [] [] [] tail)
  rw [set2] at hw
  exact ((ha.seq hc).seq hw).mono (by omega)

def finish := dispatch 3 fun z => if z.getD false then fail else
  dispatch 0 fun m => if m.isSome then fail else trim.seq (write 2 true)

theorem finish_ok (m : ℕ) (bs tail : List Bool) (z : Bool) :
    BitEffect finish (words m.bits [] bs (z::tail))
      (words [] (if m+z.toNat ≤ 0 then (prepend bs 0).bits else [])
        [decide (m+z.toNat ≤ 0)] tail) (3*m.bits.length + 3*bs.length + 5) := by
  rw [show 3*m.bits.length + 3*bs.length + 5 = 1+(3*m.bits.length + 3*bs.length + 4) by omega]
  apply dispatch_cons (b:=z) (l:=tail) rfl
  rw [set3]
  cases z
  · rw [show 3*m.bits.length + 3*bs.length + 4 = 1+(3*m.bits.length + 3*bs.length + 3) by omega]
    by_cases hm : m = 0
    · subst m
      apply dispatch_nil rfl
      have hw := write_ok 2 true (words [] (prepend bs 0).bits [] tail)
      rw [set2] at hw
      exact ((trim_ok bs tail).seq hw).mono (by omega)
    · have hne : m.bits ≠ [] := by
        intro hh
        have ht : m < 2 ^ 0 := Nat.size_le.mp (by rw [← Nat.size_eq_bits_len,hh]; exact le_rfl)
        omega
      obtain ⟨x,a,ha⟩ := List.exists_cons_of_ne_nil hne
      rw [ha]
      apply dispatch_cons (b:=x) (l:=a) rfl
      rw [set0]
      simp only [Bool.toNat_false,add_zero,Nat.le_zero,hm,ite_false,decide_false]
      exact (fail_ok a bs tail).mono (by simp)
  · simp only [Bool.toNat_true]
    exact (fail_ok m.bits bs tail).mono (by omega)

#print axioms finish_ok
end Subtractor
end CDHDLog.Machine.Public.Bits
