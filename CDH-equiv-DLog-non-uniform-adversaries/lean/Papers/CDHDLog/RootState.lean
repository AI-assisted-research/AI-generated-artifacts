import BinaryLoop

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5.1. A fixed five-register transition for computing a square root.
The odd part is 2n+1. The first phase computes z = v^n, then
w = v*z^2, r = v*z. The second phase removes residual bits.
-/
noncomputable section
namespace CDHDLog.Machine
open Bank FieldExpr
variable {p n m : ℕ} [Fact p.Prime]

def Bank.choose (x y : FieldExpr n) (A B : Fin m → Decision n) :=
  fun i => Decision.test x y (A i) (B i)

theorem Bank.eval_choose (x y : FieldExpr n) (A B : Fin m → Decision n)
    (env : Fin n → ZMod p) :
    Bank.eval (choose x y A B) env =
      if x.eval env = y.eval env then Bank.eval A env else Bank.eval B env := by
  funext i
  simp only [Bank.eval,choose,Decision.eval]
  split <;> rfl

namespace RootCode

inductive Phase (p : ℕ)
  | start (u v z : ZMod p)
  | digit (u v z : ZMod p)
  | work (u w r q : ZMod p)

open Phase

def slots : Phase p → Fin 5 → ZMod p
  | start u v z => ![0,u,v,z,0]
  | digit u v z => ![1,u,v,z,0]
  | work u w r q => ![-1,u,w,r,q]

def next : Phase p → Bool → Phase p
  | start u v z,false => digit u v z
  | start u v z,true => work u (v*(z*z)) (v*z) (v*(z*z))
  | digit u v z,false => start u v (z*z)
  | digit u v z,true => start u v (v*(z*z))
  | work u w r q,false => work u w r (q*q)
  | work u w r q,true =>
    if q = 1 then work (u*u) w r w else work (u*u) (w*(u*u)) (r*u) (w*(u*u))

private def pack5 (a b c d e : FieldExpr 5) : Fin 5 → Decision 5 :=
  ![.leaf a,.leaf b,.leaf c,.leaf d,.leaf e]

private theorem eval_pack5 (a b c d e : FieldExpr 5) (env : Fin 5 → ZMod p) :
    Bank.eval (pack5 a b c d e) env =
    ![a.eval env,b.eval env,c.eval env,d.eval env,e.eval env] := by
  funext i; fin_cases i <;> rfl

def body (b : Bool) : Fin 5 → Decision 5 :=
  let u := var 1
  let v := var 2
  let z := var 3
  let q := var 4
  let zero := add one (neg one)
  let minus := neg one
  let w := mul v (mul z z)
  let t := mul u u
  let s := mul v t
  choose (var 0) zero
    (if b then pack5 minus u w (mul v z) w else pack5 one u v z zero)
    (choose (var 0) one
      (pack5 zero u v (if b then w else mul z z) zero)
      (if b then choose q one (pack5 minus t v z v) (pack5 minus t s (mul z u) s)
        else pack5 minus u v z (mul q q)))

theorem body_correct (hp : 2 < p) (x : Phase p) (b : Bool) :
    Bank.eval (body b) (slots x) = slots (next x b) := by
  have hn : (-1 : ZMod p) ≠ 1 := by
    intro h
    have hz : (2 : ZMod p) = 0 := by linear_combination -h
    have he := congrArg ZMod.val hz
    rw [ZMod.val_ofNat_of_lt hp,ZMod.val_zero] at he
    norm_num at he
  cases x <;> cases b <;>
    simp [body,eval_choose,eval_pack5,FieldExpr.eval,slots,next,hn]
  split <;> rfl

def action (b : Bool) := transfer (body b)
def cost := max (bound (emit (body false))) (bound (emit (body true)))

theorem action_update (P : Presentation p) (hp : 2 < p) (x : Phase p) (b : Bool) :
    Update P (action b) cost (slots x) (slots (next x b)) := by
  rw [← body_correct hp x b]
  apply (transfer_update hp (body b)).mono
  cases b
  · exact le_max_left _ _
  · exact le_max_right _ _

#print axioms action_update
end RootCode
end CDHDLog.Machine
