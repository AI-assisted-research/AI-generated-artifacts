import HiddenPoint
import ResidueMachine
import OrderMachine
import OrderInputs

/-! Move the public order and generator bank past the root parameters for
the trial loop. Restore the bank afterwards and reconstruct the CRT cutoff. -/
noncomputable section
namespace CDHDLog.Machine.Public.Explicit
open Bits Bits.Regs CantorCode Labels

def beforeSearch := under.seq (rotate 16 8)
def beforeCRT := (((rotate 9 16).seq (pick 18)).seq squareTop).seq squareTop

variable {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (a : Fin 4 → ZMod p) (J : Jacobian (quintic a)) (B : Reduced (quintic a))

def bank := let := J.law; (cardJ J).bits::frame (pack a B 0)

include hp

theorem bank_load {b : ℝ} (hg : goodCurve b _ J) :
    load (bank a J B) ≤ 200*(ell p+1)^3 := by
  let := J.law
  have hn : (cardJ J).bits.length ≤ 2*ell p+1 := by
    rw [Nat.size_eq_bits_len,Nat.size_le]
    exact order_bound J hg
  have hf := frame_load (pack a B 0)
  rw [weight,order_length hp] at hf
  rw [bank,load]
  have := Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) (ell p+1)
  omega

theorem before_search {b : ℝ} (hg : goodCurve b _ J) :
    let := J.law
    BitEffect beforeSearch
      (atRest ((cardJ J).bits::(productAll p).bits::(frame (pack a B 0)++params a)))
      (atRest (params a++bank a J B))
      (1000000*(ell p+1)^8) := by
  let := J.law
  have hr := rotate_ok (bank a J B) (params a) []
  have hb : (bank a J B).length = 16 := by rw [bank,List.length_cons,frame_size]
  rw [hb,params_length,List.append_nil,List.append_nil] at hr
  have he := (under_ok (cardJ J).bits (productAll p).bits
    (frame (pack a B 0)++params a)).seq hr
  apply he.mono
  have hm := primeTail_length (ell p ^ 4) 0
  rw [primeTail_end,← productAll] at hm
  have h := bank_load hp a J B hg
  have hk := h
  rw [bank,load] at hk
  have := params_load hp a
  have := Nat.pow_le_pow_right (show 0 < ell p+1 by omega) (by decide : 2 ≤ 8)
  have := Nat.pow_le_pow_right (show 0 < ell p+1 by omega) (by decide : 3 ≤ 8)
  have h4 : ell p ^ 4 + 1 ≤ (ell p+1)^4 := by exact Nat.succ_le_of_lt (Nat.pow_lt_pow_left (by omega) (by decide))
  have hh := Nat.pow_le_pow_left h4 2
  rw [← pow_mul,show (4:ℕ)*2=8 by rfl] at hh
  omega

theorem before_crt {b : ℝ} (hg : goodCurve b _ J) (r : ZMod p) :
    BitEffect beforeCRT
      (atRest (active a r (bank a J B)))
      (atRest ((ell p ^ 4).bits::(bank a J B++(word r::params a))))
      (1000000*(ell p+1)^4) := by
  let v := bank a J B
  let u := word r::params a
  let := J.law
  have hr := rotate_ok u v []
  have hb : v.length = 16 := by rw [show v = bank a J B by rfl,bank,List.length_cons,frame_size]
  rw [hb,show u.length = 9 by rfl,List.append_nil,List.append_nil] at hr
  have h₁ := pick_ok (v++[word r,p.bits]) (ell p).bits
    (coefficients a++[word (twist a),(RootCode.schedule p).reverse])
  rw [List.length_append,hb,List.append_assoc,load_append] at h₁
  have h₂ := squareTop_ok (ell p) (v++u)
  have h₃ := squareTop_ok (ell p ^ 2) (v++u)
  rw [← pow_mul] at h₃
  have he := ((hr.seq h₁).seq h₂).seq h₃
  apply he.mono
  have hv : load v ≤ 200*(ell p+1)^3 := bank_load hp a J B hg
  have hu : load u ≤ 71*(ell p+1)^2 := by
    have := active_load a r hp []
    simp only [active,List.append_nil,load,add_zero] at this
    exact this
  simp only [load]
  have := Nat.pow_le_pow_left (Nat.add_le_add_right (length_bits (ell p)) 1) 2
  have := Nat.pow_le_pow_left (Nat.add_le_add_right (length_bits (ell p ^ 2)) 1) 2
  have := (word_bound r).trans_eq (order_length hp)
  have := order_length hp
  have := length_bits (ell p)
  have := Nat.pow_le_pow_right (show 0 < ell p+1 by omega) (by decide : 2 ≤ 4)
  have := Nat.pow_le_pow_right (show 0 < ell p+1 by omega) (by decide : 3 ≤ 4)
  have := Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) (ell p+1)
  have h2 : ell p ^ 2 + 1 ≤ (ell p+1)^2 := by nlinarith
  have hh := Nat.pow_le_pow_left h2 2
  rw [← pow_mul,show (2:ℕ)*2=4 by rfl] at hh
  omega

#print axioms before_crt
end CDHDLog.Machine.Public.Explicit
