import PublicCandidate
import FramedCountdown

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5.2. One zero-query comparison with the previously computed hidden
projection. The public candidate is formed as ((N/q)·i)·B.
-/
noncomputable section
namespace CDHDLog.Machine.Public.Explicit
open Bits Bits.Regs CantorCode Hidden

def live (i t k z L N : ℕ) := [i.bits,t.bits,k.bits,z.bits,L.bits,N.bits]
def candidateIndex := ((((pick 0).seq decrement).seq (pick 3)).seq multiply)
def setIndex := ((pick 0).seq decrement).seq (replace 1)
def accept := branch 0 (fun _ => false) fun b => if b then setIndex else pass 0

variable {K : ℕ} (i t k z L N : ℕ)

theorem index_ok (hi : i < K) (ht : t.bits.length ≤ K) (hk : k.bits.length ≤ K) (r : File) :
    BitEffect candidateIndex (atRest (live (i+1) t k z L N ++ r))
      (atRest ((k*i).bits::(live (i+1) t k z L N ++ r))) (13000*K^2) := by
  let s := z.bits::L.bits::N.bits::r
  have hh := (((pick_ok [] (i+1).bits (t.bits::k.bits::s)).seq
    (decrement_ok i _)).seq (pick_ok [i.bits,(i+1).bits,t.bits] k.bits s)).seq
      (multiply_ok k i _)
  simp only [load] at hh
  apply hh.mono
  have := length_bits i
  have := length_bits (i+1)
  have := Nat.pow_le_pow_left (show k.bits.length+i.bits.length+1 ≤ 3*K by omega) 2
  nlinarith

theorem setIndex_ok (hi : i < K) (ht : t.bits.length ≤ K) (r : File) :
    BitEffect setIndex (atRest ((i+1).bits::t.bits::r))
      (atRest ((i+1).bits::i.bits::r)) (200*K) := by
  have hh := ((pick_ok [] (i+1).bits (t.bits::r)).seq (decrement_ok i _)).seq
    (replace_ok [(i+1).bits] t.bits i.bits r)
  simp only [load] at hh
  apply hh.mono
  have := length_bits i
  have := length_bits (i+1)
  omega

theorem accept_ok (hi : i < K) (ht : t.bits.length ≤ K) (v : Bool) (r : File) :
    BitEffect accept (Labels.rest ((i+1).bits::t.bits::r) v)
      (atRest ((i+1).bits::(if v then i else t).bits::r)) (1+200*K) := by
  apply Bits.exit (bit := v) (tail := []) (t := 200*K) rfl rfl
  unfold Labels.rest
  rw [set0]
  cases v
  · exact (pass_ok _ _).mono (by omega)
  · exact setIndex_ok i t hi ht r

def scanStep := ((candidateIndex.seq withLive).seq Hidden.compare).seq accept
def scanStepCost := liveCost + 16000

variable {p : ℕ} [Fact p.Prime] (P : Presentation p)
    (a : Fin 4 → ZMod p) (J : Jacobian (quintic a)) (B D : Reduced (quintic a))
open scoped Classical

theorem scanStep_ok (hp : 2 < p)
    (hi : i < limit p) (ht : t.bits.length ≤ limit p) (hk : k.bits.length ≤ limit p)
    (hz : z.bits.length ≤ limit p) (hl : L.bits.length ≤ limit p)
    (hn : N.bits.length ≤ limit p) (r : File) (ys : List P.G) :
    let := J.law
    let bs := frame (pack a B 0) ++ r
    let hs := handles P (pack a D (k • D))
    let t' := if (k*i) • B = k • D then i else t
    Framed P scanStep ⟨atRest (live (i+1) t k z L N ++ bs),hs,ys⟩
      ⟨atRest (live (i+1) t' k z L N ++ bs),hs,ys⟩ (scanStepCost * (limit p)^2) 0 := by
  let := J.law
  let hs := handles P (pack a D (k • D))
  let bs := frame (pack a B 0) ++ r
  let u := live (i+1) t k z L N
  let test := decide ((k*i) • B = k • D)
  have hK := (weight_pos p).trans (large p)
  have hu : load u ≤ 66*limit p := by
    simp only [u,live,load]
    have := length_bits (i+1)
    omega
  have hki := (mul_length k i).trans (show k.bits.length + i.bits.length ≤ 2*limit p by
    have := length_bits i
    omega)
  have h₁ := index_ok i t k z L N hi ht hk bs
  have h₂ := withLive_ok a J B hp (k*i) hki u r rfl hu
  have h₃ := compare_class P a D (k • D) ((k*i) • B) (u++bs) ys hp
  have h₄ := accept_ok i t hi ht test (k.bits::z.bits::L.bits::N.bits::bs)
  simp only [test,decide_eq_true_eq] at h₄
  have h := ((Framed.bit (h₁.seq h₂) _ _).seq h₃).seq (Framed.bit h₄ _ _)
  apply h.mono
  · unfold scanStepCost
    nlinarith [large p]
  · exact le_rfl

#print axioms scanStep_ok
end CDHDLog.Machine.Public.Explicit
