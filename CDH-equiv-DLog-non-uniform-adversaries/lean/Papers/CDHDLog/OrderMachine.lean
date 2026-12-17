import OrderTail
import Quotient

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5.2. The complete public order-discovery loop. Given the public cutoff,
candidate product and a generator frame, the loop determines the exact
order by scalar tests and restores the product and frame for reuse.
-/
noncomputable section
namespace CDHDLog.Machine.Public.Explicit
open Bits Bits.Regs CantorCode Finset
open scoped Classical

def makeK := (((pick 0).seq (pick 3)).seq quotient).seq under

theorem makeK_ok {K : ℕ} (q z M : ℕ) (hq : 0 < q)
    (hl : q.bits.length ≤ K) (hz : z.bits.length ≤ K) (hm : M.bits.length ≤ K)
    (hK : 1 ≤ K) (r : File) :
    BitEffect makeK (atRest (q.bits::z.bits::M.bits::r))
      (atRest ((M/q).bits::q.bits::z.bits::M.bits::r)) (6000*K^2) := by
  have he := (((pick_ok [] q.bits (z.bits::M.bits::r)).seq
    (pick_ok [q.bits,q.bits,z.bits] M.bits r)).seq
    (quotient_ok M q hq (q.bits::z.bits::M.bits::r))).seq
    (under_ok (M/q).bits q.bits _)
  simp only [load] at he
  apply he.mono
  have := Nat.pow_le_pow_left (show M.bits.length+q.bits.length+1 ≤ 3*K by omega) 2
  have := bits_mono (Nat.div_le_self M q)
  nlinarith

def testPrime := (makeK.seq probe).seq includeIf
def orderStep := ifPrime testPrime (pass 0)
def stepTime (p : ℕ) := 2800*(ell p ^ 4 + 1)^3 + (19000 + probeCost)*(limit p)^2

variable {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (a : Fin 4 → ZMod p) (J : Jacobian (quintic a)) (x : Reduced (quintic a))
include hp

theorem testPrime_ok (i z : ℕ) (hi : i < ell p ^ 4) (hz : z.bits.length ≤ limit p)
    (r : File) :
    let := J.law
    let B := frame (pack a x 0)
    let M := productAll p
    let q := i+1
    BitEffect testPrime (atRest (q.bits::z.bits::M.bits::(B++r)))
      (atRest (q.bits::(if (M/q) • x = 0 then z else q*z).bits::M.bits::(B++r)))
      ((19000 + probeCost)*(limit p)^2) := by
  let := J.law
  let B := frame (pack a x 0)
  let M := productAll p
  let q := i+1
  have hk : 1 ≤ limit p := (weight_pos p).trans (large p)
  have hq : q.bits.length ≤ limit p :=
    (length_bits q).trans ((show q ≤ ell p ^ 4 + 1 by omega).trans (cutoff p))
  have hm := product_length p
  have h₁ := makeK_ok q z M (Nat.succ_pos i) hq hz hm hk (B++r)
  have h₂ := probe_ok a J x hp (large p) q z M (M/q) hq hz hm
    ((bits_mono (Nat.div_le_self M q)).trans hm) r
  have h₃ := include_if ((M/q) • x = 0) q z hq hz hk (M.bits::(B++r))
  apply ((h₁.seq h₂).seq h₃).mono
  exact le_of_eq (by ring)

theorem orderStep_ok (i : ℕ) (hi : i < ell p ^ 4) (r : File) :
    let := J.law
    let B := frame (pack a x 0)
    let M := productAll p
    let S := discover x (smallPrimes p)
    BitEffect orderStep (atRest ((i+1).bits::(remaining S (i+1)).bits::M.bits::(B++r)))
      (atRest ((i+1).bits::(remaining S i).bits::M.bits::(B++r))) (stepTime p) := by
  let := J.law
  let B := frame (pack a x 0)
  let M := productAll p
  let S := discover x (smallPrimes p)
  have he := selected_step J x i hi
  dsimp only at he ⊢
  let z := remaining S (i+1)
  have hf : BitEffect (if (i+1).Prime then testPrime else pass 0)
      (atRest ((i+1).bits::z.bits::M.bits::(B++r)))
      (atRest ((i+1).bits::(remaining S i).bits::M.bits::(B++r)))
      ((19000 + probeCost)*(limit p)^2) := by
    unfold S
    rw [he]
    split
    · exact testPrime_ok hp a J x i z hi (remaining_length S (filter_subset _ _) _) r
    · have hk := (weight_pos p).trans (large p)
      exact (pass_ok _ _).mono (by nlinarith)
  apply (ifPrime_ok (i+1) _ hf).mono
  exact Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) _

def findOrder := insertOne.seq (countdown orderStep)
def orderTime (p : ℕ) :=
  6*(ell p ^ 4)+11 + (ell p ^ 4*(2+stepTime p+70*(ell p ^ 4))+3)

theorem findOrder_ok {b : ℝ} (hg : goodCurve b _ J) (hx : generates J x) (r : File) :
    let := J.law
    let B := frame (pack a x 0)
    let M := productAll p
    BitEffect findOrder (atRest ((ell p ^ 4).bits::M.bits::(B++r)))
      (atRest ((cardJ J).bits::M.bits::(B++r))) (orderTime p) := by
  let := J.law
  let B := frame (pack a x 0)
  let M := productAll p
  let S := discover x (smallPrimes p)
  have hs : S ⊆ smallPrimes p := filter_subset _ _
  have he := countdown_ok (fun i => (remaining S i).bits::M.bits::(B++r))
    (ell p ^ 4) (stepTime p) (fun i hi => orderStep_ok hp a J x i hi r)
  have hm : ∏ q ∈ S, q = cardJ J := (order_found J hg x hx).2
  rw [remaining_start S hs,remaining_end S hs,hm] at he
  exact ((insert_one _ _).seq he).mono
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 6 (length_bits _)) _) _)

#print axioms findOrder_ok
end CDHDLog.Machine.Public.Explicit
