import TrialSearch
import HiddenPoint
import ResidueMachine
import OrderMachine

/-! Uniform polynomial clocks for order recovery, hidden point preparation
and CRT reconstruction. They are selected before the prime and group. -/
noncomputable section
namespace CDHDLog.Machine.Public.Explicit
open Bits.Regs CantorCode Polynomial Filter

theorem eventually_outer : ∀ᶠ p : ℕ in atTop, outerCount p < p := by
  filter_upwards [large_cutoff] with p hp
  unfold outerCount
  have h₁ : ell p ≤ ell p^2 := Nat.le_self_pow (by decide) _
  have h₂ : 1000*ell p^2 ≤ (1000*ell p^2)^2 := Nat.le_self_pow (by decide) _
  omega

def limitClock : Polynomial ℕ := (X+1)^3+(X^4+1)^2

def orderClock : Polynomial ℕ :=
  let step := 2800*(X^4+1)^3+C (19000+probeCost)*limitClock^2
  6*X^4+11+(X^4*(2+step+70*X^4)+3)

def pointClock : Polynomial ℕ :=
  let n := X^2+2*X+1
  let size := 71*(X+1)^2 + 200*(X+1)^3
  let steps := n*(C RootCode.cost*X+2)+1
  2000*(X+1)+1000*(X+1)^2+(5*n+5*X+2*size+9)+(steps+122)+(3*X+2*size+2)

def scanClock : Polynomial ℕ := X^4*(2+C scanStepCost*limitClock^2+70*X^4)+3

def residueClock : Polynomial ℕ :=
  let k := limitClock
  7400*k^2 + ((2*X+1)*(C digitBound*X+7)+8*k+4*(242*k+71*(X+1)^2)+12)+
    scanClock+2756+600*k

def crtClock : Polynomial ℕ :=
  let n := X^4
  let t := 7000*limitClock^3+(1+(residueClock+4010000*limitClock^3))
  12*n+17+(n*(2+t+70*n)+3)

theorem point_clock (p : ℕ) :
    pointClock.eval (ell p) = Labels.pointTime p (200*(ell p+1)^3) := by
  simp only [pointClock,Labels.pointTime,RootCode.steps,eval_add,eval_mul,eval_C,eval_X,
    eval_one,eval_pow,eval_ofNat]

variable {p : ℕ} [Fact p.Prime] (hp : 2 < p)
include hp

theorem limit_clock : limitClock.eval (ell p) = limit p := by
  simp only [limitClock,limit,weight,order_length hp,eval_add,eval_X,eval_one,eval_pow]

theorem order_clock : orderClock.eval (ell p) = orderTime p := by
  simp only [orderClock,orderTime,stepTime,eval_add,eval_mul,eval_C,eval_X,
    eval_one,eval_pow,eval_ofNat,limit_clock hp]

theorem crt_clock : crtClock.eval (ell p) = crtTime p (residueTime p (71*(ell p+1)^2)) := by
  simp only [crtClock,crtTime,passTime,residueClock,residueTime,scanClock,scanTime,
    eval_add,eval_mul,eval_C,eval_X,eval_one,eval_pow,eval_ofNat,limit_clock hp]

#print axioms eventually_outer
#print axioms order_clock
#print axioms point_clock
#print axioms crt_clock
end CDHDLog.Machine.Public.Explicit
