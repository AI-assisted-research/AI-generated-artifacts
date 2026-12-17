import PublicUpdate
import Nonsquare

/-! Run the same five-register square-root schedule publicly to prepare
the explicit affine generator. Extract the fourth register afterwards. -/
noncomputable section
namespace CDHDLog.Machine.Public.Explicit
open Bits Bits.Regs RootCode Implicit

variable {p : ℕ} [Fact p.Prime]

def rootTick (b : Bool) := transfer (RootCode.body b)
def rootTickCost := max (transferCost (RootCode.body false)) (transferCost (RootCode.body true))

theorem tick_ok (hp : 2 < p) (x : Phase p) (b : Bool) :
    Update (rootTick b) rootTickCost (slots x) (slots (RootCode.next x b)) := by
  rw [← body_correct hp x b]
  apply (transfer_update hp (RootCode.body b) _).mono
  cases b
  · exact le_max_left _ _
  · exact le_max_right _ _

def rootResult : Fin 1 → Decision 5 := fun _ => .leaf (.var 3)
def publicRoot := (fold (fun b => step 5 (rootTick b))).seq (transfer rootResult)

def rootTime (l : ℕ) :=
  let n := l^2+2*l+1
  n*((rootTickCost+44*(5+1)+18)*(l+1)^3+12*n+2)+3 + transferCost rootResult*(l+1)^3

theorem publicRoot_ok (P : Presentation p) (hp : 2 < p) (h v : ZMod p) (hv : v ≠ 0) (u : File) :
    BitEffect publicRoot
      (atRest ((schedule p).reverse::(frame (slots (init (nonsquare h) v)) ++ u)))
      (atRest (word (root P h v)::p.bits::u)) (rootTime (ell p)) := by
  let x := init (nonsquare h) v
  let y := (schedule p).foldl RootCode.next x
  have he : slots y 3 = root P h v := by
    apply P.label.injective
    rw [root,Equiv.apply_symm_apply]
    exact scheduled P _ v hv
  have ht := iterate slots RootCode.next (tick_ok hp) (schedule p) x u
  have hw := transfer_update hp rootResult (slots y) u
  have hf : frame (Bank.eval rootResult (slots y)) = [word (root P h v),p.bits] := by
    simp [frame,env,List.ofFn_succ,Bank.eval,rootResult,Decision.eval,FieldExpr.eval,he]
  rw [hf] at hw
  unfold Cubic at hw
  apply (ht.seq hw).mono
  unfold weight rootTime
  rw [order_length hp]
  have := schedule_length p
  dsimp only
  gcongr

#print axioms publicRoot_ok
end CDHDLog.Machine.Public.Explicit
