import Primorial

/-! A mixed-radix version of CRT. The running representative z is
canonical modulo L. A new small prime q contributes one digit. -/
noncomputable section
namespace CDHDLog.Machine.Public.Bits.Regs

def crtDigit (r q z L : ℕ) := ((L%q)^(q-2)%q * (q+r-z%q))%q

def crtValue (r q z L : ℕ) := z + L * crtDigit r q z L

theorem crt_lt (r q z L : ℕ) (hq : 0 < q) (hz : z < L) :
    crtValue r q z L < q*L := by
  have ht : crtDigit r q z L < q := Nat.mod_lt _ hq
  have hh := Nat.mul_le_mul_left L (show crtDigit r q z L + 1 ≤ q from ht)
  rw [Nat.mul_add,mul_one,mul_comm L q] at hh
  unfold crtValue
  omega

theorem crt_mod (r q z L : ℕ) (hq : q.Prime) (hc : Nat.Coprime q L) :
    crtValue r q z L ≡ r [MOD q] ∧ crtValue r q z L ≡ z [MOD L] := by
  have : Fact q.Prime := ⟨hq⟩
  have hn : (L : ZMod q) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact hq.coprime_iff_not_dvd.mp hc
  have he : (L : ZMod q) * (L : ZMod q)^(q-2) = 1 := by
    rw [← pow_succ',show q-2+1=q-1 by have := hq.two_le; omega,ZMod.pow_card_sub_one_eq_one hn]
  constructor
  · rw [← ZMod.natCast_eq_natCast_iff]
    unfold crtValue crtDigit
    rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_mod,Nat.cast_mul,ZMod.natCast_mod,
      Nat.cast_pow,ZMod.natCast_mod,Nat.cast_sub (by have := Nat.mod_lt z hq.pos; omega),
      Nat.cast_add,ZMod.natCast_mod,ZMod.natCast_self,zero_add,← mul_assoc,he,one_mul]
    ring
  · rw [← ZMod.natCast_eq_natCast_iff]
    simp [crtValue]

theorem crt_residue (d q L : ℕ) (hq : q.Prime) (hc : Nat.Coprime q L) (hL : 0 < L) :
    crtValue (d%q) q (d%L) L = d%(q*L) := by
  obtain ⟨hq',hL'⟩ := crt_mod (d%q) q (d%L) L hq hc
  have he : crtValue (d%q) q (d%L) L ≡ d [MOD q*L] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨hq'.trans (Nat.mod_modEq _ _),hL'.trans (Nat.mod_modEq _ _)⟩
  unfold Nat.ModEq at he
  rwa [Nat.mod_eq_of_lt (crt_lt _ _ _ _ hq.pos (Nat.mod_lt d hL))] at he

#print axioms crt_residue
end CDHDLog.Machine.Public.Bits.Regs
