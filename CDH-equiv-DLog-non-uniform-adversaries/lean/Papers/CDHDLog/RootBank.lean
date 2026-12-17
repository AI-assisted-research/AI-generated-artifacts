import RootParams

/-! Arrange the explicit coefficient registers, evaluate f(1) and
initialize the square-root vector for the public affine base point. -/
noncomputable section
namespace CDHDLog.Machine.Public.Explicit
open Bits Bits.Regs RootCode Implicit

variable {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (a : Fin 4 → ZMod p)

def copyCoeffs (k : ℕ) :=
  (((pick (k+3)).seq (pick (k+3))).seq (pick (k+3))).seq (pick (k+3))

theorem copyCoeffs_ok (v u : File) :
    BitEffect (copyCoeffs v.length) (atRest (v++(coefficients a ++ u)))
      (atRest (coefficients a ++ (v++(coefficients a ++ u))))
      (8*load v+300*(p.bits.length+1)) := by
  let w := fun i => word (a i)
  have h₁ := pick_ok (v++[w 0,w 1,w 2]) (w 3) u
  have h₂ := pick_ok (w 3::(v++[w 0,w 1])) (w 2) (w 3::u)
  have h₃ := pick_ok (w 2::w 3::(v++[w 0])) (w 1) (w 2::w 3::u)
  have h₄ := pick_ok (w 1::w 2::w 3::v) (w 0) (w 1::w 2::w 3::u)
  simp only [List.append_assoc,List.cons_append,List.nil_append,List.length_cons,
    List.length_append,List.length_nil,load_append,load] at h₁ h₂ h₃ h₄
  have ht := ((h₁.seq h₂).seq h₃).seq h₄
  apply ht.mono
  have hw (i : Fin 4) : (w i).length ≤ p.bits.length := word_bound _
  have := hw 0
  have := hw 1
  have := hw 2
  have := hw 3
  omega

def rootSeed : Fin 5 → Decision 5 :=
  let v : FieldExpr 5 := .add (.add (.add (.add .one (.var 4)) (.var 3)) (.var 2)) (.var 1)
  let z : Decision 5 := .leaf (.add .one (.neg .one))
  ![z,.leaf (.var 0),.leaf v,.leaf .one,z]

def startVector := ![twist a,a 0,a 1,a 2,a 3]
def initialRoot := init (nonsquare (a 0)) ((quintic a).eval 1)

theorem rootSeed_eval : Bank.eval rootSeed (startVector a) = slots (initialRoot a) := by
  funext i
  fin_cases i <;> simp [rootSeed,startVector,initialRoot,slots,init,Bank.eval,
    Decision.eval,FieldExpr.eval,quintic,twist]

def seedWords := ((pick 0).seq (copyCoeffs 3)).seq (pick 11)

include hp

theorem seedWords_ok (u : File) :
    BitEffect seedWords (atRest (params a ++ u))
      (atRest (frame (startVector a) ++ (params a ++ u))) (1200*(ell p+1)) := by
  let v := word (twist a)::(schedule p).reverse::u
  have h₁ := pick_ok [] p.bits ((ell p).bits::(coefficients a ++ v))
  have h₂ := copyCoeffs_ok a [p.bits,p.bits,(ell p).bits] v
  have h₃ := pick_ok (coefficients a ++ p.bits::dataWords a) (word (twist a)) ((schedule p).reverse::u)
  have he := (h₁.seq h₂).seq h₃
  have hf : frame (startVector a) = word (twist a)::(coefficients a ++ [p.bits]) := by
    simp [frame,startVector,env,List.ofFn_succ,coefficients]
  rw [hf]
  simp only [params,List.append_assoc,List.cons_append]
  apply he.mono
  simp only [load_append,load,order_length hp]
  have hload := data_load hp a
  rw [dataWords,load,load,order_length hp] at hload
  have := (word_bound (twist a)).trans_eq (order_length hp)
  have := data_load hp a
  omega

def startRoot := seedWords.seq (transfer rootSeed)

theorem startRoot_ok (u : File) :
    BitEffect startRoot (atRest (params a ++ u))
      (atRest (frame (slots (initialRoot a)) ++ (params a ++ u)))
      (1200*(ell p+1)+transferCost rootSeed*(ell p+1)^3) := by
  have he := transfer_update hp rootSeed (startVector a) (params a ++ u)
  rw [rootSeed_eval] at he
  unfold Cubic weight at he
  rw [order_length hp] at he
  exact (seedWords_ok hp a u).seq he

#print axioms startRoot_ok
end CDHDLog.Machine.Public.Explicit
