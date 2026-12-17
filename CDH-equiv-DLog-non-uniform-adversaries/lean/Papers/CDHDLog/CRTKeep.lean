import FactorFlag

/-! Restore the current counter after combining a new residue. -/
noncomputable section
namespace CDHDLog.Machine.Public.Bits.Regs

def copyFour := (((pick 3).seq (pick 3)).seq (pick 3)).seq (pick 3)

theorem copyFour_ok (a b c d : Word) (u : File) :
    BitEffect copyFour (atRest (a::b::c::d::u))
      (atRest (a::b::c::d::a::b::c::d::u))
      (170*(a.length+b.length+c.length+d.length+1)) := by
  have hh := (((pick_ok [a,b,c] d u).seq (pick_ok [d,a,b] c _)).seq
    (pick_ok [c,d,a] b _)).seq (pick_ok [b,c,d] a _)
  simp only [load] at hh
  exact hh.mono (by omega)

def keepUpdate := (((copyFour.seq crt).seq (replace 3)).seq (replace 3)).seq erase

theorem keepUpdate_ok (d q L K : ℕ) (u : File) (hq : q.Prime)
    (hc : Nat.Coprime q L) (hL : 0 < L)
    (hk : q.bits.length+1 ≤ K) (hl : L.bits.length ≤ K) :
    BitEffect keepUpdate (atRest ((d%q).bits::q.bits::(d%L).bits::L.bits::u))
      (atRest (q.bits::(d%(q*L)).bits::(q*L).bits::u)) (4010000*K^3) := by
  have h₁ := copyFour_ok (d%q).bits q.bits (d%L).bits L.bits u
  have h₂ := crt_update d q L ((d%q).bits::q.bits::(d%L).bits::L.bits::u) hq hc hL
  have h₃ := replace_ok [(q*L).bits,(d%q).bits,q.bits] (d%L).bits (d%(q*L)).bits (L.bits::u)
  have h₄ := replace_ok [(d%q).bits,q.bits,(d%(q*L)).bits] L.bits (q*L).bits u
  have he := (((h₁.seq h₂).seq h₃).seq h₄).seq (erase_ok (d%q).bits [] [] _)
  simp only [load] at he
  apply he.mono
  have := bits_mono (Nat.mod_lt d hq.pos).le
  have := bits_mono (Nat.mod_lt d hL).le
  have := bits_mono (Nat.mod_lt d (Nat.mul_pos hq.pos hL)).le
  have := mul_length q L
  have hb : (q.bits.length+L.bits.length+1)^3 ≤ 8*K^3 := by
    have := Nat.pow_le_pow_left (show q.bits.length+L.bits.length+1 ≤ 2*K by omega) 3
    linarith
  have : K ≤ K^3 := Nat.le_self_pow (by decide) _
  omega

#print axioms keepUpdate_ok
end CDHDLog.Machine.Public.Bits.Regs
