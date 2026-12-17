import PublicField
import Decisions

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5. Public field negation and inversion at arbitrary fixed stack depth.
The inverse of zero is zero, as in the hidden arithmetic compiler.
-/
noncomputable section
namespace CDHDLog.Machine.Public.Explicit
open Bits Bits.Regs
variable {p : ℕ} [Fact p.Prime] {u : File}

def unary (f : Fragment) (k : ℕ) := (((pick (k+1)).seq exchange).seq f).seq under

theorem unary_ok (h : Small p u) (x y : ZMod p) (r : File) {f : Fragment} {C : ℕ}
    (hf : ∀ t : File, Cubic p f (word x::p.bits::t) (word y::p.bits::t) C) :
    Cubic p (unary f u.length) (word x :: file p u r) (word y :: file p u r)
      (22*u.length + 100 + C) := by
  have hp := pick_ok (word x::u) p.bits r
  have hf' := hf (file p u r)
  unfold Cubic at hf'
  have he := (((hp.seq (exchange_ok _ _ _)).seq hf').seq (under_ok (word y) p.bits _))
  apply he.mono
  rw [load]
  have hx := (word_bound x).trans (weight_length p)
  have hy := (word_bound y).trans (weight_length p)
  have hw := weight_length p
  have := weight_pos p
  nlinarith [h.load_bound]

theorem minus_ok (h : Small p u) (x : ZMod p) (r : File) :
    Cubic p (unary negate u.length) (word x :: file p u r) (word (-x) :: file p u r)
      (22*u.length + 100 + 440) := by
  apply unary_ok h
  intro t
  have he : (-x).val = (p-x.val)%p := by
    have hc : ((p-x.val : ℕ) : ZMod p) = -x := by
      rw [Nat.cast_sub x.val_lt.le,ZMod.natCast_self,ZMod.natCast_zmod_val,zero_sub]
    simpa [ZMod.val_natCast] using (congrArg ZMod.val hc).symm
  unfold word
  rw [he]
  apply (negate_ok _ _ x.val_lt t).mono
  have := weight_pos p
  have := weight_length p
  omega

def reciprocal := (((pick 1).seq exponent).seq under).seq power

theorem reciprocal_value (hp : 2 < p) (x : ZMod p) :
    (x⁻¹).val = x.val^(p-2)%p := by
  have he : x^(p-2) = x⁻¹ := by
    by_cases h : x = 0
    · simp [h,show p-2 ≠ 0 by omega]
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ,show p-2+1 = p-1 by omega,ZMod.pow_card_sub_one_eq_one h]
  have hc : ((x.val^(p-2) : ℕ) : ZMod p) = x⁻¹ := by
    rw [Nat.cast_pow,ZMod.natCast_zmod_val,he]
  simpa only [ZMod.val_natCast] using (congrArg ZMod.val hc).symm

theorem reciprocal_ok (hp : 2 < p) (x : ZMod p) (r : File) :
    Cubic p reciprocal (word x::p.bits::r) (word x⁻¹::p.bits::r) 258000 := by
  have hh := (((pick_ok [word x] p.bits r).seq (exponent_ok p _)).seq
    (under_ok (p-2).bits p.bits _)).seq
      (power_ok (p-2) x.val p (by omega) x.val_lt r)
  simp only [load] at hh
  unfold word
  rw [reciprocal_value hp]
  apply hh.mono
  have hx := word_bound x
  have hl := bits_mono (Nat.sub_le p 2)
  have ht : ((p-2).bits.length+p.bits.length+1)^3 ≤ 8*weight p := by
    have := Nat.pow_le_pow_left (show (p-2).bits.length+p.bits.length+1 ≤
      2*(p.bits.length+1) by omega) 3
    unfold weight
    linarith
  have := weight_length p
  have := weight_pos p
  omega

theorem inverse_ok (hp : 2 < p) (h : Small p u) (x : ZMod p) (r : File) :
    Cubic p (unary reciprocal u.length) (word x :: file p u r) (word x⁻¹ :: file p u r)
      (22*u.length + 100 + 258000) :=
  unary_ok h x x⁻¹ r (reciprocal_ok hp x)

#print axioms inverse_ok
end CDHDLog.Machine.Public.Explicit
