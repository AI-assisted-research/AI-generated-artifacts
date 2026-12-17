import PublicProjection

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5.2. A reusable, zero-query public test of k·B ≠ 0. The output is an
ordinary binary word, followed by the same generator frame as on entry.
-/
noncomputable section
namespace CDHDLog.Machine.Public.Explicit
open Bits Bits.Regs CantorCode Polynomial
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {f : Pol p}

private theorem unique_pair {x y : Reduced f} (hu : x.u = y.u) (hv : x.v = y.v) : x = y := by
  cases x; cases y; cases hu; cases hv; rfl

theorem zero_iff (J : Jacobian f) (y : Reduced f) :
    let := J.law
    y = 0 ↔ y.u.coeff 1 = 0 ∧ y.u.coeff 2 = 0 := by
  let := J.law
  constructor
  · intro h
    rw [h,J.zeroU]
    simp [coeff_one]
  · rintro ⟨h₁,h₂⟩
    have hc : y.u = C (y.u.coeff 0) := by
      simpa [Finset.sum_range_succ,h₁,h₂] using
        (y.u.as_sum_range_C_mul_X_pow' (n := 3) (Nat.lt_succ_of_le y.small))
    have hu := eq_one_of_monic_natDegree_zero y.monic (by rw [hc,natDegree_C])
    have hv := y.lower
    rw [hu,degree_one] at hv
    have he : y.v = 0 := by
      by_contra hn
      rw [degree_eq_natDegree hn] at hv
      simp at hv
    exact unique_pair (hu.trans J.zeroU.symm) (he.trans J.zeroV.symm)

def zeroExpr : FieldExpr 14 := .add .one (.neg .one)

def flag : Decision 14 :=
  .test (.var 10) zeroExpr
    (.test (.var 11) zeroExpr (.leaf zeroExpr) (.leaf .one))
    (.leaf .one)

def reset (j : Fin 14) : Decision 14 :=
  if j.val < 9 then .leaf (.var j) else if j.val = 9 then .leaf .one else .leaf zeroExpr

def marked : Fin 15 → Decision 14 := Fin.cons flag reset

variable (a : Fin 4 → ZMod p) (J : Jacobian (quintic a)) (x y : Reduced (quintic a))

theorem flag_ok :
    let := J.law
    flag.eval (pack a x y) = if y = 0 then 0 else 1 := by
  let := J.law
  dsimp only
  have he := zero_iff J y
  dsimp only at he
  rw [he]
  have h₁ : pack a x y 10 = y.u.coeff 1 := rfl
  have h₂ : pack a x y 11 = y.u.coeff 2 := rfl
  simp only [flag,Decision.eval,FieldExpr.eval,zeroExpr,h₁,h₂,add_neg_cancel]
  split_ifs <;> tauto

theorem reset_ok :
    let := J.law
    Bank.eval reset (pack a x y) = pack a x 0 := by
  let := J.law
  funext j
  fin_cases j <;> simp [Bank.eval,reset,Decision.eval,FieldExpr.eval,pack,zeroExpr,J.zeroU,J.zeroV,coeff_one]

theorem marked_ok :
    let := J.law
    frame (Bank.eval marked (pack a x y)) =
      (if y = 0 then [] else [true]) :: frame (pack a x 0) := by
  let := J.law
  have he : Bank.eval marked (pack a x y) =
      Fin.cons (flag.eval (pack a x y)) (Bank.eval reset (pack a x y)) := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    · simp [Bank.eval,marked]
  dsimp only
  rw [he,flag_ok a J,reset_ok a J]
  simp only [frame,env,List.nil_append,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,List.cons_append]
  split <;> simp [word,ZMod.val_one]

def test := scalar.seq (transfer marked)
def testTime (p k : ℕ) := elapsed p k + transferCost marked * weight p

theorem test_ok (hp : 2 < p) (k : ℕ) (r : File) :
    let := J.law
    let B := frame (pack a x 0)
    BitEffect test (atRest (k.bits :: (B ++ r)))
      (atRest ((if k • x = 0 then [] else [true]) :: (B ++ r))) (testTime p k) := by
  let := J.law
  have he := transfer_update hp marked (pack a x (k • x)) r
  rw [marked_ok a J,List.cons_append] at he
  exact (scalar_ok hp a J x k r).seq he

#print axioms test_ok
end CDHDLog.Machine.Public.Explicit
