import PublicRoot

/-! Prepare public root parameters from the order, bit length and
the normalized quintic coefficients, preserving the original values. -/
noncomputable section
namespace CDHDLog.Machine.Public.Explicit
open Bits Bits.Regs RootCode Implicit

variable {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (a : Fin 4 → ZMod p)

def coefficients : File := [word (a 0),word (a 1),word (a 2),word (a 3)]
def dataWords := p.bits::(ell p).bits::coefficients a
def twist := (nonsquare (a 0))^oddPart p
def params := dataWords a ++ [word (twist a),(schedule p).reverse]

omit [Fact p.Prime] in
theorem data_length : (dataWords a).length = 6 := rfl
theorem params_length : (params a).length = 8 := rfl

include hp

theorem data_load : load (dataWords a) ≤ 36*(ell p+1) := by
  have hw (i : Fin 4) : (word (a i)).length ≤ ell p := (word_bound _).trans_eq (order_length hp)
  simp only [dataWords,coefficients,load,order_length hp]
  have := length_bits (ell p)
  have := hw 0
  have := hw 1
  have := hw 2
  have := hw 3
  omega

theorem params_load : load (params a) ≤ 60*(ell p+1)^2 := by
  rw [params,load_append,load,load,load,List.length_reverse]
  have := (word_bound (twist a)).trans_eq (order_length hp)
  nlinarith [data_load hp a,schedule_length p]

def searchParams := (((((pick 0).seq (pick 3)).seq (pick 3)).seq searchOffset).seq under)

theorem searchParams_ok (u : File) :
    BitEffect searchParams (atRest (dataWords a ++ u))
      (atRest (word (nonsquare (a 0))::p.bits::(dataWords a ++ u)))
      (266000*(ell p+1)^4) := by
  let v := dataWords a ++ u
  have h₁ := pick_ok [] p.bits ((ell p).bits::(coefficients a ++ u))
  have h₂ := pick_ok [p.bits,p.bits,(ell p).bits] (word (a 0))
    (word (a 1)::word (a 2)::word (a 3)::u)
  have h₃ := pick_ok [word (a 0),p.bits,p.bits] (ell p).bits (coefficients a ++ u)
  have he := ((((h₁.seq h₂).seq h₃).seq (searchOffset_ok hp (a 0) v)).seq
    (under_ok (word (nonsquare (a 0))) (word (a 0)) _))
  simp only [load,order_length hp] at he
  apply he.mono
  have := length_bits (ell p)
  have := (word_bound (a 0)).trans_eq (order_length hp)
  have := (word_bound (nonsquare (a 0))).trans_eq (order_length hp)
  have : ell p+1 ≤ (ell p+1)^4 := Nat.le_self_pow (by decide) _
  omega

def powerParams := ((((searchParams.seq (pick 1)).seq oddWord).seq power).seq under)

theorem powerParams_ok (u : File) :
    BitEffect powerParams (atRest (dataWords a ++ u))
      (atRest (word (twist a)::(dataWords a ++ u))) (525000*(ell p+1)^4) := by
  let v := dataWords a ++ u
  let ξ := nonsquare (a 0)
  have hk : (oddPart p).bits.length ≤ p.bits.length := by
    rw [oddPart_bits,List.length_cons,order_length hp]
    have := split_length hp
    omega
  have ht := ((((searchParams_ok hp a u).seq (pick_ok [word ξ] p.bits v)).seq
    (oddWord_ok hp _)).seq (publicPower_ok ξ (oddPart p) hk v)).seq
    (under_ok (word (twist a)) p.bits v)
  simp only [load,order_length hp] at ht
  apply ht.mono
  have := (word_bound ξ).trans_eq (order_length hp)
  have := (word_bound (twist a)).trans_eq (order_length hp)
  have : ell p+1 ≤ (ell p+1)^4 := Nat.le_self_pow (by decide) _
  have := Nat.pow_le_pow_right (show 0<ell p+1 by omega) (show 3≤4 by decide)
  omega

def prepareParams := ((((pick 0).seq rootBits).seq (bury 6)).seq powerParams).seq (bury 6)

theorem prepareParams_ok (u : File) :
    BitEffect prepareParams (atRest (dataWords a ++ u))
      (atRest (params a ++ u)) (526000*(ell p+1)^4) := by
  have h₁ := pick_ok [] p.bits ((ell p).bits::(coefficients a ++ u))
  have h₂ := bury_ok (dataWords a) (schedule p).reverse u
  have h₃ := bury_ok (dataWords a) (word (twist a)) ((schedule p).reverse::u)
  have ht := ((((h₁.seq (rootBits_ok hp (dataWords a ++ u))).seq h₂).seq
    (powerParams_ok hp a _)).seq h₃)
  rw [params,List.append_assoc]
  simp only [data_length,List.length_reverse,order_length hp,show load []=0 by rfl] at ht
  apply ht.mono
  have := (word_bound (twist a)).trans_eq (order_length hp)
  have := data_load hp a
  have := schedule_length p
  have := Nat.pow_le_pow_right (show 0<ell p+1 by omega) (show 2≤4 by decide)
  nlinarith

#print axioms prepareParams_ok
end CDHDLog.Machine.Public.Explicit
