import SubgroupTest
import Rotate
import Primorial

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5.2. Repeated generator-order tests with three live registers above
the public curve frame. Tests keep the three words and the frame intact.
-/
noncomputable section
namespace CDHDLog.Machine.Public.Explicit
open Bits Bits.Regs CantorCode
open scoped Classical

variable {p K : ℕ} [Fact p.Prime] (a : Fin 4 → ZMod p)
    (J : Jacobian (quintic a)) (x : Reduced (quintic a))

def probe := ((across 3 15).seq test).seq (across 15 3)
def probeCost := perBit + transferCost marked + 20000

theorem probe_ok (hp : 2 < p) (hK : weight p ≤ K)
    (q z M k : ℕ) (hq : q.bits.length ≤ K) (hz : z.bits.length ≤ K)
    (hm : M.bits.length ≤ K) (hk : k.bits.length ≤ K) (r : File) :
    let := J.law
    let B := frame (pack a x 0)
    let e := if k • x = 0 then [] else [true]
    BitEffect probe (atRest (k.bits :: q.bits :: z.bits :: M.bits :: (B++r)))
      (atRest (e :: q.bits :: z.bits :: M.bits :: (B++r))) (probeCost*K^2) := by
  let := J.law
  let B := frame (pack a x 0)
  let e : Word := if k • x = 0 then [] else [true]
  let u := [q.bits,z.bits,M.bits]
  have h₁ := across_ok k.bits u B r
  have h₂ := test_ok a J x hp k (u++r)
  have h₃ := across_ok e B u r
  have hb : B.length = 15 := frame_size _
  have hu : u.length = 3 := rfl
  rw [hb,hu] at h₁ h₃
  have hh := (h₁.seq h₂).seq h₃
  apply hh.mono
  have hpk : 1 ≤ K := (weight_pos p).trans hK
  have h₄ : load B ≤ 165*K :=
    (frame_load (pack a x 0)).trans (Nat.mul_le_mul_left _ hK)
  have h₅ : load u ≤ 33*K := by simp only [u,load]; omega
  have h₆ : e.length ≤ 1 := by unfold e; split <;> decide
  have ht : testTime p k ≤ (perBit + transferCost marked + 700)*K^2 := by
    have hl := Nat.mul_le_mul hk (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_left (perBit+44*(14+1)+18) hK) (Nat.mul_le_mul_left 12 hk))
      (le_rfl : 2 ≤ 2))
    have ht := Nat.mul_le_mul_left (transferCost marked) (hK.trans
      (show K ≤ K^2 by nlinarith))
    unfold testTime elapsed
    nlinarith
  unfold probeCost
  nlinarith

def includeIf := (write 3 false).seq (conditional (pass 0) multiplyNext)

theorem include_if (P : Prop) [Decidable P] (q z : ℕ)
    (hq : q.bits.length ≤ K) (hz : z.bits.length ≤ K) (hK : 1 ≤ K) (r : File) :
    BitEffect includeIf (atRest ((if P then [] else [true]) :: q.bits :: z.bits :: r))
      (atRest (q.bits :: (if P then z else q*z).bits :: r)) (13000*K^2) := by
  let e : ℕ := if P then 0 else 1
  have he : e.bits = if P then [] else [true] := by unfold e; split <;> rfl
  have hp : (0 = e) ↔ P := by unfold e; split <;> simp_all
  have hf : BitEffect (if 0=e then pass 0 else multiplyNext)
      (atRest (q.bits::z.bits::r)) (atRest (q.bits::(if P then z else q*z).bits::r))
      (12600*K^2) := by
    simp only [hp]
    split
    · exact (pass_ok _ _).mono (by nlinarith)
    · apply (multiplyNext_ok q z r).mono
      have := Nat.pow_le_pow_left (show q.bits.length+z.bits.length+1 ≤ 3*K by omega) 2
      nlinarith
  have hw := write_ok 3 false (words [] [] [] (encode (e.bits::q.bits::z.bits::r)))
  rw [set3] at hw
  rw [← he]
  apply (hw.seq (conditional_ok 0 e _ hf)).mono
  have hl : e.bits.length ≤ 1 := by rw [he]; split <;> decide
  rw [show (0:ℕ).bits.length = 0 by rfl]
  nlinarith

#print axioms probe_ok
end CDHDLog.Machine.Public.Explicit
