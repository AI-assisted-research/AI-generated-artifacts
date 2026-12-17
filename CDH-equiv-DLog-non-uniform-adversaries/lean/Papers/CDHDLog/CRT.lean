import CRTSteps

/-! CRT update on the public register file. Each call consumes a residue,
the next prime, the current result and the accumulated modulus. -/
noncomputable section
namespace CDHDLog.Machine.Public.Bits.Regs

def crtMerge := (((pick 3).seq multiply).seq (pick 2)).seq add

theorem crtMerge_ok (t q z L : ℕ) (rest : File) (ht : t < q) (hz : z < L) :
    BitEffect crtMerge (atRest (t.bits::q.bits::z.bits::L.bits::rest))
      (atRest ((z+L*t).bits::q.bits::z.bits::L.bits::rest))
      (2000*(q.bits.length+L.bits.length+1)^2) := by
  have hh := (((pick_ok [t.bits,q.bits,z.bits] L.bits rest).seq (multiply_ok L t _)).seq
    (pick_ok [(L*t).bits,q.bits] z.bits _)).seq (add_ok z (L*t) _)
  simp only [load] at hh
  apply hh.mono
  have := bits_mono ht.le
  have := bits_mono hz.le
  have := mul_length L t
  have := Nat.pow_le_pow_left (show L.bits.length+t.bits.length+1 ≤ q.bits.length+L.bits.length+1 by omega) 2
  nlinarith

def crtFinish := ((((((pick 3).seq (pick 2)).seq multiply).seq (replace 3)).seq under).seq under)

theorem crtFinish_ok (x q z L : ℕ) (rest : File) (hx : x < q*L) (hz : z < L) :
    BitEffect crtFinish (atRest (x.bits::q.bits::z.bits::L.bits::rest))
      (atRest (x.bits::(q*L).bits::rest)) (2000*(q.bits.length+L.bits.length+1)^2) := by
  have hh := ((pick_ok [x.bits,q.bits,z.bits] L.bits rest).seq
    (pick_ok [L.bits,x.bits] q.bits _)).seq (multiply_ok q L _)
  have he := ((hh.seq (replace_ok [x.bits,q.bits,z.bits] L.bits (q*L).bits rest)).seq
    (under_ok x.bits q.bits _)).seq (under_ok x.bits z.bits _)
  simp only [load] at he
  apply he.mono
  have := bits_mono hx.le
  have := bits_mono hz.le
  have := mul_length q L
  nlinarith

def crt := (crtAdjust.seq crtMerge).seq crtFinish

theorem crt_ok (r q z L : ℕ) (rest : File) (hq : q.Prime) (hr : r < q) (hz : z < L) :
    BitEffect crt (atRest (r.bits::q.bits::z.bits::L.bits::rest))
      (atRest ((crtValue r q z L).bits::(q*L).bits::rest))
      (500000*(q.bits.length+L.bits.length+1)^3) := by
  have ht := crtAdjust_ok r q z L rest hq hr hz
  have he := (ht.seq (crtMerge_ok (crtDigit r q z L) q z L rest
    (Nat.mod_lt _ hq.pos) hz)).seq (crtFinish_ok _ _ _ _ rest (crt_lt r q z L hq.pos hz) hz)
  apply he.mono
  have := Nat.pow_le_pow_right (show 0<q.bits.length+L.bits.length+1 by omega) (show 2≤3 by decide)
  omega

theorem crt_update (d q L : ℕ) (rest : File) (hq : q.Prime) (hc : Nat.Coprime q L)
    (hL : 0 < L) :
    BitEffect crt (atRest ((d%q).bits::q.bits::(d%L).bits::L.bits::rest))
      (atRest ((d%(q*L)).bits::(q*L).bits::rest))
      (500000*(q.bits.length+L.bits.length+1)^3) := by
  rw [← crt_residue d q L hq hc hL]
  exact crt_ok _ _ _ _ rest hq (Nat.mod_lt _ hq.pos) (Nat.mod_lt _ hL)

#print axioms crt_update
end CDHDLog.Machine.Public.Bits.Regs
