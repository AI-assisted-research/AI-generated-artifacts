import RootBank
import PublicProjection

/-! Generator frame for the actual reduced pair (X−1,y) and zero
accumulator. The square root is computed from public bits only. -/
noncomputable section
namespace CDHDLog.Machine.Public.Explicit
open Bits Bits.Regs RootCode Implicit CantorCode Polynomial
variable {p : ℕ} [Fact p.Prime] (P : Presentation p) (hp : 2 < p)
    (a : Fin 4 → ZMod p)

def ordinate := root P (a 0) ((quintic a).eval 1)
def evaluateRoot := (startRoot.seq (pick 13)).seq publicRoot
def ordinateTime (l : ℕ) :=
  1200*(l+1)+transferCost rootSeed*(l+1)^3+500*(l+1)^3+rootTime l

include hp in
theorem evaluateRoot_ok (hv : (quintic a).eval 1 ≠ 0) (u : File) :
    BitEffect evaluateRoot (atRest (params a ++ u))
      (atRest (word (ordinate P a)::p.bits::(params a ++ u))) (ordinateTime (ell p)) := by
  let e := slots (initialRoot a)
  have he := pick_ok (frame e ++ (dataWords a ++ [word (twist a)])) (schedule p).reverse u
  rw [List.length_append,frame_size,List.length_append,data_length,List.length_singleton,
    List.append_assoc,List.append_assoc,List.singleton_append,List.length_reverse] at he
  have hh : BitEffect (pick 13) (atRest (frame e ++ (params a ++ u)))
      (atRest ((schedule p).reverse::(frame e ++ (params a ++ u)))) (500*(ell p+1)^3) := by
    simp only [params,List.append_assoc,List.cons_append]
    apply he.mono
    rw [load_append,load_append,load,load]
    have hw := frame_load e
    unfold weight at hw
    rw [order_length hp] at hw
    have := (word_bound (twist a)).trans_eq (order_length hp)
    have := data_load hp a
    have := schedule_length p
    have := Nat.pow_le_pow_right (show 0<ell p+1 by omega) (show 2≤3 by decide)
    nlinarith
  exact ((startRoot_ok hp a u).seq hh).seq (publicRoot_ok P hp (a 0) _ hv _)

def pointMap : Fin 14 → Decision 5 :=
  let z : Decision 5 := .leaf (.add .one (.neg .one))
  ![.leaf (.var 0),.leaf (.var 1),.leaf (.var 2),.leaf (.var 3),
    .leaf (.neg .one),.leaf .one,z,.leaf (.var 4),z,.leaf .one,z,z,z,z]

def pointVector (y : ZMod p) := ![a 0,a 1,a 2,a 3,y]

variable (J : Jacobian (quintic a))

theorem pointMap_eval (y : ZMod p) (hy : y^2 = (quintic a).eval 1) :
    let := J.law
    Bank.eval pointMap (pointVector a y) = pack a (affine _ _ _ hy) 0 := by
  let := J.law
  funext j
  fin_cases j <;> simp [Bank.eval,pointMap,pointVector,Decision.eval,FieldExpr.eval,pack,
    affine,J.zeroU,J.zeroV,coeff_one,coeff_X,coeff_C]

def makePoint := (copyCoeffs 4).seq (transfer pointMap)

include hp in
theorem makePoint_ok (y : ZMod p) (hy : y^2 = (quintic a).eval 1) (u : File) :
    let := J.law
    BitEffect makePoint (atRest (word y::p.bits::(params a ++ u)))
      (atRest (frame (pack a (affine _ _ _ hy) 0) ++ (params a ++ u)))
      (600*(ell p+1)+transferCost pointMap*(ell p+1)^3) := by
  let := J.law
  have h₁ := copyCoeffs_ok a [word y,p.bits,p.bits,(ell p).bits]
    (word (twist a)::(schedule p).reverse::u)
  have h₂ := transfer_update hp pointMap (pointVector a y) (params a ++ u)
  rw [pointMap_eval a J y hy] at h₂
  unfold Cubic weight at h₂
  rw [order_length hp] at h₂
  have he : frame (pointVector a y) = coefficients a ++ [word y,p.bits] := by
    simp [frame,pointVector,env,List.ofFn_succ,coefficients]
  apply BitEffect.seq _ h₂
  rw [he]
  apply h₁.mono
  simp only [load,order_length hp]
  have := (word_bound y).trans_eq (order_length hp)
  have := length_bits (ell p)
  omega

#print axioms evaluateRoot_ok
#print axioms makePoint_ok
end CDHDLog.Machine.Public.Explicit
