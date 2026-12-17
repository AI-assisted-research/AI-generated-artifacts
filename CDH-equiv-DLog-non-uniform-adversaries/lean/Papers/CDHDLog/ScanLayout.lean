import ScanLoop

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5.2. Register shuffles and public arithmetic around a residue scan.
The modulus is read from the public generator frame.
-/
noncomputable section
namespace CDHDLog.Machine.Public.Explicit
open Bits Bits.Regs CantorCode

def rememberQ := (pick 0).seq (bury 19)
def forgetK := (under.seq (expose 19)).seq exchange
def getScalar := (((((pick 0).seq (pick 4)).seq quotient).seq under).seq exchange).seq insertZero
def getPowers := (((pick 20).seq exponent).seq under).seq (pick 3)
def enterScan := (rememberQ.seq getScalar).seq getPowers

def arguments (q z L N : ℕ) := [q.bits,z.bits,L.bits,N.bits]
variable {p K : ℕ} (q z L N : ℕ)

theorem rememberQ_ok (hq : q.bits.length ≤ K) (u r : File)
    (hu : u.length = 15) (hl : load u ≤ 165*K)
    (hz : z.bits.length ≤ K) (hL : L.bits.length ≤ K) (hN : N.bits.length ≤ K)
    (hK : 1 ≤ K) :
    BitEffect rememberQ (atRest (arguments q z L N ++ (u++r)))
      (atRest (arguments q z L N ++ (u++q.bits::r))) (600*K) := by
  have hh := bury_ok (arguments q z L N ++ u) q.bits r
  rw [List.append_assoc,List.append_assoc,List.length_append,hu,load_append] at hh
  have he := (pick_ok [] q.bits (z.bits::L.bits::N.bits::(u++r))).seq hh
  simp only [arguments,load] at he
  apply he.mono
  omega

theorem forgetK_ok (k d : ℕ) (hk : k.bits.length ≤ K) (hd : d.bits.length ≤ K)
    (hq : q.bits.length ≤ K) (u r : File)
    (hu : u.length = 15) (hl : load u ≤ 165*K)
    (hz : z.bits.length ≤ K) (hL : L.bits.length ≤ K) (hN : N.bits.length ≤ K)
    (hK : 1 ≤ K) :
    BitEffect forgetK (atRest (d.bits::k.bits::z.bits::L.bits::N.bits::(u++q.bits::r)))
      (atRest (d.bits::(arguments q z L N ++ (u++r)))) (600*K) := by
  have hh := expose_ok (arguments d z L N ++ u) q.bits r
  rw [List.append_assoc,List.append_assoc,List.length_append,hu,load_append] at hh
  have he := ((under_ok d.bits k.bits _).seq hh).seq (exchange_ok q.bits d.bits _)
  simp only [arguments,load] at he
  apply he.mono
  omega

theorem getScalar_ok (hq : q.bits.length ≤ K) (hz : z.bits.length ≤ K)
    (hL : L.bits.length ≤ K) (hN : N.bits.length ≤ K)
    (hK : 1 ≤ K) (hq' : 0 < q) (r : File) :
    BitEffect getScalar (atRest (arguments q z L N ++ r))
      (atRest (live q 0 (N/q) z L N ++ r)) (6000*K^2) := by
  have he := (((((pick_ok [] q.bits (z.bits::L.bits::N.bits::r)).seq
    (pick_ok [q.bits,q.bits,z.bits,L.bits] N.bits r)).seq
    (quotient_ok N q hq' (q.bits::z.bits::L.bits::N.bits::r))).seq
    (under_ok (N/q).bits q.bits _)).seq (exchange_ok (N/q).bits q.bits _)).seq (insert_zero _ _)
  simp only [load] at he
  apply he.mono
  have := Nat.pow_le_pow_left (show N.bits.length+q.bits.length+1 ≤ 3*K by omega) 2
  have := bits_mono (Nat.div_le_self N q)
  nlinarith

theorem getPowers_ok (hq : q.bits.length ≤ K) (hz : z.bits.length ≤ K)
    (hL : L.bits.length ≤ K) (hN : N.bits.length ≤ K) (hp : p.bits.length ≤ K)
    (u r : File) (hu : u.length = 14) (hl : load u ≤ 154*K) (hK : 1 ≤ K) :
    BitEffect getPowers (atRest (live q 0 (N/q) z L N ++ (u++p.bits::r)))
      (atRest ((N/q).bits::(p-2).bits::(live q 0 (N/q) z L N ++ (u++p.bits::r)))) (800*K) := by
  have h₁ := pick_ok (live q 0 (N/q) z L N ++ u) p.bits r
  rw [List.append_assoc,List.length_append,hu,load_append] at h₁
  have h₂ := pick_ok [(p-2).bits,q.bits,(0:ℕ).bits] (N/q).bits (z.bits::L.bits::N.bits::(u++p.bits::r))
  have he := ((h₁.seq (exponent_ok p _)).seq (under_ok _ _ _)).seq h₂
  simp only [load,live,show (0:ℕ).bits.length = 0 by rfl] at he
  apply he.mono
  have := bits_mono (Nat.div_le_self N q)
  have := bits_mono (Nat.sub_le p 2)
  omega

variable [Fact p.Prime] (e : Fin 14 → ZMod p)

theorem enterScan_ok (hq : q.bits.length ≤ limit p) (hz : z.bits.length ≤ limit p)
    (hL : L.bits.length ≤ limit p) (hN : N.bits.length ≤ limit p) (hq' : 0 < q) (r : File) :
    BitEffect enterScan (atRest (arguments q z L N ++ (frame e++r)))
      (atRest ((N/q).bits::(p-2).bits::(live q 0 (N/q) z L N ++ (frame e++q.bits::r))))
      (7400*(limit p)^2) := by
  have hK := (weight_pos p).trans (large p)
  have hl : load (frame e) ≤ 165*limit p := (frame_load e).trans (Nat.mul_le_mul_left _ (large p))
  have h₁ := rememberQ_ok q z L N hq (frame e) r (frame_size e) hl hz hL hN hK
  have h₂ := getScalar_ok q z L N hq hz hL hN hK hq' (frame e ++ q.bits::r)
  have h₃ := getPowers_ok q z L N hq hz hL hN ((weight_length p).trans (large p)) (env e)
    (q.bits::r) (env_size e) ((env_load e).trans (Nat.mul_le_mul_left _ (large p))) hK
  simp only [frame,List.append_assoc,List.singleton_append] at h₁ h₂ ⊢
  apply ((h₁.seq h₂).seq h₃).mono
  nlinarith

#print axioms enterScan_ok
end CDHDLog.Machine.Public.Explicit
