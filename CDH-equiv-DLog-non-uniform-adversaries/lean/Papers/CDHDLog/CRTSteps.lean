import CRTValue
import ModularPower

/-! Public bit-stack blocks for the mixed-radix correction. -/
noncomputable section
namespace CDHDLog.Machine.Public.Bits.Regs

def crtDiff := ((((pick 1).seq add).seq (pick 2)).seq (modulo 1)).seq diff

theorem crtDiff_ok (r q z L : ℕ) (rest : File) (hq : q.Prime) (hr : r < q) (hz : z < L) :
    BitEffect crtDiff (atRest (r.bits::q.bits::z.bits::L.bits::rest))
      (atRest ((q+r-z%q).bits::q.bits::z.bits::L.bits::rest))
      (800*(q.bits.length+L.bits.length+1)^2) := by
  have hp := pick_ok [r.bits] q.bits (z.bits::L.bits::rest)
  have he := ((((hp.seq (add_ok q r _)).seq
    (pick_ok [(q+r).bits,q.bits] z.bits (L.bits::rest))).seq
    (modulo_ok z q hq.pos [(q+r).bits] _)).seq (diff_ok _ _ _))
  simp only [load] at he
  apply he.mono
  have := bits_mono hz.le
  have := bits_mono hr.le
  have := bits_mono (Nat.mod_lt z hq.pos).le
  have h : (q+r).bits.length ≤ q.bits.length+1 := by have := Adder.add_length q r; omega
  have := Nat.pow_le_pow_left (show z.bits.length+q.bits.length+1 ≤ q.bits.length+L.bits.length+1 by omega) 2
  nlinarith

def crtInv := (((((((pick 1).seq (pick 4)).seq reduce).seq
    (pick 1)).seq twoWord).seq diff).seq power).seq under

theorem crtInv_ok (w q z L : ℕ) (rest : File) (hq : q.Prime)
    (hw : w.bits.length ≤ q.bits.length+1) (hz : z < L) :
    BitEffect crtInv (atRest (w.bits::q.bits::z.bits::L.bits::rest))
      (atRest (((L%q)^(q-2)%q).bits::w.bits::q.bits::z.bits::L.bits::rest))
      (260000*(q.bits.length+L.bits.length+1)^3) := by
  have hp := pick_ok [w.bits] q.bits (z.bits::L.bits::rest)
  have hl := pick_ok [q.bits,w.bits,q.bits,z.bits] L.bits rest
  have h₁ := ((hp.seq hl).seq (reduce_ok L q hq.pos _)).seq
    (pick_ok [(L%q).bits] q.bits _)
  have h₂ := ((h₁.seq (twoWord_ok _)).seq (diff_ok 2 q _)).seq
    (power_ok (q-2) (L%q) q hq.one_lt (Nat.mod_lt _ hq.pos) _)
  have he := h₂.seq (under_ok ((L%q)^(q-2)%q).bits q.bits _)
  simp only [load,show (2:ℕ).bits.length = 2 by decide] at he
  apply he.mono
  have := bits_mono hz.le
  have := bits_mono (Nat.mod_lt L hq.pos).le
  have := bits_mono (Nat.mod_lt ((L%q)^(q-2)) hq.pos).le
  have := bits_mono (Nat.sub_le q 2)
  have hb : ((q-2).bits.length+q.bits.length+1)^3 ≤ 8*(q.bits.length+L.bits.length+1)^3 := by
    have := Nat.pow_le_pow_left (show (q-2).bits.length+q.bits.length+1 ≤
      2*(q.bits.length+L.bits.length+1) by omega) 3
    linarith
  nlinarith [Nat.zero_le (q.bits.length^3),Nat.zero_le (L.bits.length^3),
    Nat.zero_le (q.bits.length^2*L.bits.length),Nat.zero_le (L.bits.length^2*q.bits.length)]

def crtAdjust := ((crtDiff.seq crtInv).seq multiply).seq reduce

theorem crtAdjust_ok (r q z L : ℕ) (rest : File) (hq : q.Prime) (hr : r < q) (hz : z < L) :
    BitEffect crtAdjust (atRest (r.bits::q.bits::z.bits::L.bits::rest))
      (atRest ((crtDigit r q z L).bits::q.bits::z.bits::L.bits::rest))
      (280000*(q.bits.length+L.bits.length+1)^3) := by
  let w := q+r-z%q
  let a := (L%q)^(q-2)%q
  have hw : w.bits.length ≤ q.bits.length+1 := by
    apply (bits_mono (Nat.sub_le _ _)).trans
    have := Adder.add_length q r
    have := bits_mono hr.le
    omega
  have ha : a.bits.length ≤ q.bits.length := bits_mono (Nat.mod_lt _ hq.pos).le
  have he := (((crtDiff_ok r q z L rest hq hr hz).seq (crtInv_ok w q z L rest hq hw hz)).seq
    (multiply_ok a w _)).seq (reduce_ok (a*w) q hq.pos _)
  apply he.mono
  let N := q.bits.length+L.bits.length+1
  have h₁ := Nat.pow_le_pow_left (show a.bits.length+w.bits.length+1 ≤ 2*N by unfold N; omega) 2
  have h₂ := Nat.pow_le_pow_left (show (a*w).bits.length+q.bits.length+1 ≤ 3*N by
    unfold N; have := mul_length a w; omega) 2
  have h₃ := Nat.pow_le_pow_right (show 0<N by unfold N; omega) (show 2≤3 by decide)
  unfold N at h₁ h₂ h₃
  nlinarith

#print axioms crtAdjust_ok
end CDHDLog.Machine.Public.Bits.Regs
