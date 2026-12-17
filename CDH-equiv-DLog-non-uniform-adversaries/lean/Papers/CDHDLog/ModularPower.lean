import PowBase
import Modulo

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5. Public modular exponentiation on the word stack. Each iteration
handles one exponent bit and restores the original modulus.
-/
noncomputable section
namespace CDHDLog.Machine.Public.Bits.Regs

def modulo (k : ℕ) := (((pick (k+1)).seq exchange).seq reduce).seq under

theorem modulo_ok (n p : ℕ) (hp : 0 < p) (u r : File) :
    BitEffect (modulo u.length) (atRest (n.bits::(u++p.bits::r)))
      (atRest ((n%p).bits::(u++p.bits::r)))
      (2*load u+400*(n.bits.length+p.bits.length+1)^2) := by
  have hh := pick_ok (n.bits::u) p.bits r
  have he := ((hh.seq (exchange_ok p.bits n.bits _)).seq (reduce_ok n p hp _)).seq
    (under_ok (n%p).bits p.bits _)
  rw [load] at he
  apply he.mono
  have := bits_mono (Nat.mod_le n p)
  nlinarith

namespace Power
def step (b : Bool) := ((product b).seq (modulo 3)).seq (replace 1)

theorem step_ok {K n p : ℕ} (hp : 1 < p) (hn : n < p) (hk : p.bits.length < K)
    (b : Bool) (z : ℕ) (a : Word) (r : File) (hz : z < p) (ha : a.length < K) :
    BitEffect (step b) (atRest (a::z.bits::n.bits::p.bits::r))
      (atRest (a::(next n p z b).bits::n.bits::p.bits::r)) (32000*K^2) := by
  have hl := (bits_mono hz.le).trans_lt hk
  have hm := (bits_mono hn.le).trans_lt hk
  have he := ((product_ok ha hl hm b (p.bits::r)).seq
    (modulo_ok (raw n z b) p (by omega) [a,z.bits,n.bits] r)).seq
      (replace_ok [a] z.bits (next n p z b).bits (n.bits::p.bits::r))
  simp only [load] at he
  apply he.mono
  have := raw_bound n z b
  have := bits_mono (show next n p z b ≤ p from (Nat.mod_lt _ (by omega)).le)
  have := Nat.pow_le_pow_left (show (raw n z b).bits.length+p.bits.length+1 ≤ 4*K by omega) 2
  nlinarith

theorem loop_ok (m n p : ℕ) (hp : 1 < p) (hn : n < p) (r : File) :
    BitEffect (fold step) (atRest (m.bits::(1:ℕ).bits::n.bits::p.bits::r))
      (atRest ((n^m%p).bits::n.bits::p.bits::r))
      (m.bits.length*(32000*(m.bits.length+p.bits.length+1)^2+2)+3) := by
  let K := m.bits.length+p.bits.length+1
  let ok := fun k (z : ℕ) => z < p ∧ k < K
  have iter : ∀ (v : Bool) (z : ℕ) (tail : Word), ok (tail.length+1) z →
      ok tail.length (next n p z v) ∧
      BitEffect (step v) (atRest (tail::z.bits::n.bits::p.bits::r))
        (atRest (tail::(next n p z v).bits::n.bits::p.bits::r)) (32000*K^2) := by
    intro v z tail hz
    obtain ⟨hl,ht⟩ := hz
    exact ⟨⟨Nat.mod_lt _ (by omega),by omega⟩,
      step_ok hp hn (by unfold K; omega) v z tail r hl (by omega)⟩
  have h₀ : ok m.bits.reverse.length 1 := ⟨hp,by rw [List.length_reverse]; unfold K; omega⟩
  have he := fold_ok (fun z : ℕ => z.bits :: n.bits :: p.bits :: r)
    (next n p) ok iter m.bits.reverse 1 h₀
  rw [List.reverse_reverse,List.length_reverse,value m n p hp] at he
  exact he
end Power

def power := (insertOne.seq (fold Power.step)).seq under

theorem power_ok (m n p : ℕ) (hp : 1 < p) (hn : n < p) (r : File) :
    BitEffect power (atRest (m.bits::n.bits::p.bits::r)) (atRest ((n^m%p).bits::p.bits::r))
      (32100*(m.bits.length+p.bits.length+1)^3) := by
  have he := ((insert_one m.bits _).seq (Power.loop_ok m n p hp hn r)).seq
    (under_ok (n^m%p).bits n.bits _)
  apply he.mono
  have := bits_mono hn.le
  have := bits_mono (Nat.mod_lt (n^m) (show 0 < p by omega)).le
  nlinarith

#print axioms power_ok
end CDHDLog.Machine.Public.Bits.Regs
