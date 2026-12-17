import FinalValue
import Orders

/-! §5.2. Complete public decoding of the CRT output. Compute d·B
explicitly and return the exponent as raw canonical bits on stack 3. -/
noncomputable section
namespace CDHDLog.Machine.Public.Explicit
open Bits Bits.Regs CantorCode Polynomial

def decode := ((cut 1 2).seq scalar).seq outputValue

def decodeTime : Polynomial ℕ :=
  let n := 2*X+1
  let t := n*(C (perBit+44*(14+1)+18)*(X+1)^3+12*n+2)+3
  let y := 350*(X+1)^3+C (transferCost extractResult)*(X+1)^3+140*(X+1)^2
  80*(X+1)+t+y

theorem decode_time (l : ℕ) :
    decodeTime.eval l =
      80*(l+1)+((2*l+1)*((perBit+44*(14+1)+18)*(l+1)^3+12*(2*l+1)+2)+3)+outputTime l := by
  simp only [decodeTime,outputTime,eval_add,eval_mul,eval_pow,eval_X,eval_one,eval_C,eval_ofNat]

variable {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (a : Fin 4 → ZMod p) (J : Jacobian (quintic a)) (B : Reduced (quintic a))

include hp in
theorem decode_ok {b : ℝ} (hg : goodCurve b _ J) (r x y : ZMod p) (hr : r ≠ 0)
    (hy : y^2 = (quintic a).eval (r*x)) (d : ℕ) (hd : d < cardJ J)
    (he : let := J.law; d • B = affine _ _ _ hy) :
    let := J.law
    let N := cardJ J
    BitEffect decode
      (atRest (d.bits::N.bits::N.bits::(frame (pack a B 0) ++ (word r::params a))))
      (words [] [] [] x.val.bits) (decodeTime.eval (ell p)) := by
  let := J.law
  let N := cardJ J
  let u := frame (pack a B 0) ++ (word r::params a)
  have hc := cut_ok [d.bits] [N.bits,N.bits] u
  have hs := scalar_ok hp a J B d (word r::params a)
  dsimp only at hs he
  rw [he] at hs
  have ht := (hc.seq hs).seq (outputValue_ok hp a B r x y hr hy)
  apply ht.mono
  rw [decode_time]
  have hl : N.bits.length ≤ 2*ell p + 1 := by
    rw [Nat.size_eq_bits_len,Nat.size_le]
    exact order_bound J hg
  have hk : d.bits.length ≤ 2*ell p+1 := (bits_mono hd.le).trans hl
  apply Nat.add_le_add_right
  apply Nat.add_le_add
  · simp only [load]; omega
  · unfold elapsed weight
    rw [order_length hp]
    gcongr

#print axioms decode_ok
end CDHDLog.Machine.Public.Explicit
