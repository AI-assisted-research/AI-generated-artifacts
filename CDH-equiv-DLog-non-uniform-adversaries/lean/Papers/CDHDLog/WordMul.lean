import WordFold

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5. Uniform public shift-and-add multiplication on the register stack.
Only the top two words are consumed. A quadratic transition bound suffices.
-/
noncomputable section
namespace CDHDLog.Machine.Public.Bits.Regs

def under := ((pop 3 1).seq erase).seq (push 1 3)

theorem under_ok (a b : Word) (r : File) :
    BitEffect under (atRest (a::b::r)) (atRest (a::r)) (6*a.length+6*b.length+9) :=
  (((read1 a [] [] (b::r)).seq (erase_ok b a [] r)).seq (write1 a [] [] r)).mono (by omega)

def insertZero := ((pop 3 1).seq (write 3 false)).seq (push 1 3)

theorem insert_zero (a : Word) (r : File) :
    BitEffect insertZero (atRest (a::r)) (atRest (a::[]::r)) (6*a.length+6) := by
  have hw := write_ok 3 false (words [] a [] (encode r))
  rw [set3] at hw
  exact (((read1 a [] [] r).seq hw).seq (write1 a [] [] ([]::r))).mono (by omega)

namespace Mul
def next (n z : ℕ) (b : Bool) := if b then n+(z+z) else z+z

theorem next_bound (n z : ℕ) (b : Bool) :
    (next n z b).bits.length ≤ max n.bits.length z.bits.length + 2 := by
  have := Adder.add_length z z
  have := Adder.add_length n (z+z)
  cases b <;> simp only [next,ite_true,Bool.false_eq_true,ite_false] <;> omega

theorem value (m n : ℕ) : m.bits.reverse.foldl (next n) 0 = m*n := by
  induction m using Nat.binaryRec' with
  | zero => simp
  | bit a m hm ih =>
    rw [Nat.bits_append_bit m a hm,List.reverse_cons,List.foldl_append,ih]
    cases a <;> simp [next,Nat.bit] <;> ring

def twice := ((pick 1).seq (pick 2)).seq add

theorem twice_ok (a : Word) (z : ℕ) (r : File) :
    BitEffect twice (atRest (a::z.bits::r)) (atRest ((z+z).bits::a::z.bits::r))
      (32*a.length+64*z.bits.length+80) := by
  have h₁ := pick_ok [a] z.bits r
  have h₂ := pick_ok [z.bits,a] z.bits r
  have he := (h₁.seq h₂).seq (add_ok z z (a::z.bits::r))
  simp only [load] at he
  exact he.mono (by omega)

def step : Bool → Fragment
  | false => twice.seq (replace 1)
  | true => (((twice.seq (pick 3)).seq add).seq (replace 1))

theorem step_ok (b : Bool) (z n : ℕ) (a : Word) (r : File) :
    BitEffect (step b) (atRest (a::z.bits::n.bits::r)) (atRest (a::(next n z b).bits::n.bits::r))
      (200*(a.length+z.bits.length+n.bits.length+2)) := by
  have ht := twice_ok a z (n.bits::r)
  have hr := replace_ok [a] z.bits (next n z b).bits (n.bits::r)
  have := Adder.add_length z z
  have := next_bound n z b
  simp only [load] at hr
  cases b
  · exact (ht.seq hr).mono (by omega)
  · have hp := pick_ok [(z+z).bits,a,z.bits] n.bits r
    simp only [load] at hp
    have ha := add_ok n (z+z) (a::z.bits::n.bits::r)
    exact (((ht.seq hp).seq ha).seq hr).mono (by omega)

theorem loop_ok (m n : ℕ) (r : File) :
    BitEffect (fold step) (atRest (m.bits::[]::n.bits::r)) (atRest ((m*n).bits::n.bits::r))
      (m.bits.length*(600*(2*m.bits.length+n.bits.length+2)+2)+3) := by
  let K := 2*m.bits.length+n.bits.length
  let ok := fun k (z : ℕ) => max z.bits.length n.bits.length + 2*k ≤ K
  have iter : ∀ (v : Bool) (z : ℕ) (tail : Word), ok (tail.length+1) z →
      ok tail.length (next n z v) ∧
      BitEffect (step v) (atRest (tail::z.bits::n.bits::r))
        (atRest (tail::(next n z v).bits::n.bits::r)) (600*(K+2)) := by
    intro v z tail hz
    unfold ok at *
    have := next_bound n z v
    exact ⟨by omega,(step_ok v z n tail r).mono (by omega)⟩
  have h₀ : ok m.bits.reverse.length 0 := by
    simp [ok,K,add_comm]
  have he := fold_ok (fun z : ℕ => z.bits :: n.bits :: r) (next n) ok iter m.bits.reverse 0 h₀
  rw [List.reverse_reverse,List.length_reverse,value] at he
  exact he
end Mul

theorem mul_length (m n : ℕ) : (m*n).bits.length ≤ m.bits.length+n.bits.length := by
  have hm : m < 2 ^ m.bits.length := Nat.size_le.mp (by rw [Nat.size_eq_bits_len])
  have hn : n < 2 ^ n.bits.length := Nat.size_le.mp (by rw [Nat.size_eq_bits_len])
  rw [Nat.size_eq_bits_len,Nat.size_le,pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt hm hn

def multiply := (insertZero.seq (fold Mul.step)).seq under

theorem multiply_ok (m n : ℕ) (r : File) :
    BitEffect multiply (atRest (m.bits::n.bits::r)) (atRest ((m*n).bits::r))
      (1300 * (m.bits.length+n.bits.length+1)^2) := by
  have h := ((insert_zero m.bits (n.bits::r)).seq (Mul.loop_ok m n r)).seq
    (under_ok (m*n).bits n.bits r)
  apply h.mono
  have := mul_length m n
  nlinarith

#print axioms multiply_ok
end CDHDLog.Machine.Public.Bits.Regs
