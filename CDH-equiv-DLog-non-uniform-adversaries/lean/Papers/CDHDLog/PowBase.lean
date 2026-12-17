import WordMul
import ModStep

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5. Public modular exponentiation. The base is a canonical residue and
the exponent and modulus occupy binary words.
-/
noncomputable section
namespace CDHDLog.Machine.Public.Bits.Regs

def unitWord := (write 0 true).seq (push 0 3)

theorem unit_word (b : Word) (r : File) :
    BitEffect unitWord (words [] b [] (encode r)) (words [] b [] (encode ((1:ℕ).bits::r))) 6 := by
  have hw := write_ok 0 true (words [] b [] (encode r))
  rw [set0] at hw
  exact hw.seq (write0 [true] b [] r)

def insertOne := ((pop 3 1).seq unitWord).seq (push 1 3)

theorem insert_one (a : Word) (r : File) :
    BitEffect insertOne (atRest (a::r)) (atRest (a::(1:ℕ).bits::r)) (6*a.length+11) :=
  (((read1 a [] [] r).seq (unit_word a r)).seq (write1 a [] [] _)).mono (by omega)

namespace Power

def raw (n z : ℕ) (b : Bool) := if b then n*(z*z) else z*z
def next (n p z : ℕ) (b : Bool) := raw n z b % p

theorem raw_bound (n z : ℕ) (b : Bool) :
    (raw n z b).bits.length ≤ n.bits.length + 2*z.bits.length := by
  have := mul_length z z
  have := mul_length n (z*z)
  cases b <;> simp only [raw,ite_true,Bool.false_eq_true,ite_false] <;> omega

theorem value (m n p : ℕ) (hp : 1 < p) :
    m.bits.reverse.foldl (next n p) 1 = n^m % p := by
  induction m using Nat.binaryRec' with
  | zero => simp [Nat.mod_eq_of_lt hp]
  | bit a m hm ih =>
    rw [Nat.bits_append_bit m a hm,List.reverse_cons,List.foldl_append,ih]
    cases a <;> simp [next,raw,Nat.bit,two_mul,pow_add,pow_succ',Nat.mul_mod]

def square := ((pick 1).seq (pick 2)).seq multiply
def product : Bool → Fragment
  | false => square
  | true => (square.seq (pick 3)).seq multiply

variable {K : ℕ} {a : Word} {z n : ℕ}

theorem product_ok (ha : a.length < K) (hz : z.bits.length < K) (hn : n.bits.length < K)
    (b : Bool) (r : File) :
    BitEffect (product b) (atRest (a::z.bits::n.bits::r))
      (atRest ((raw n z b).bits::a::z.bits::n.bits::r)) (24000*K^2) := by
  have h₁ := pick_ok [a] z.bits (n.bits::r)
  have h₂ := pick_ok [z.bits,a] z.bits (n.bits::r)
  have hs := (h₁.seq h₂).seq (multiply_ok z z (a::z.bits::n.bits::r))
  have hs' : BitEffect square (atRest (a::z.bits::n.bits::r))
      (atRest ((z*z).bits::a::z.bits::n.bits::r)) (6000*K^2) := by
    simp only [load] at hs
    apply hs.mono
    have := Nat.pow_le_pow_left (show z.bits.length+z.bits.length+1 ≤ 2*K by omega) 2
    nlinarith
  cases b
  · exact hs'.mono (by omega)
  · have hh := pick_ok [(z*z).bits,a,z.bits] n.bits r
    simp only [load] at hh
    apply ((hs'.seq hh).seq (multiply_ok n (z*z) (a::z.bits::n.bits::r))).mono
    have := mul_length z z
    have := Nat.pow_le_pow_left (show n.bits.length+(z*z).bits.length+1 ≤ 3*K by omega) 2
    nlinarith

#print axioms product_ok
end Power
end CDHDLog.Machine.Public.Bits.Regs
