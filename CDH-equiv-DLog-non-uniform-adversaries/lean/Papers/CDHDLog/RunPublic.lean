import Arrange
import Clock

/-! The public prefix uses the four supplied field elements and the bit
length. It constructs a generator and finds the group order by public tests. -/
noncomputable section
namespace CDHDLog.Machine.Public.Explicit
open Bits Bits.Regs CantorCode Polynomial

def runPublic :=
  (((prepare.seq primeInputs).seq prepareGenerator).seq findOrder).seq beforeSearch

def publicClock : Polynomial ℕ :=
  7400*(X+1)^2+(40000*(X+1)^2+9300*(X^4+1)^5)+generatorTime+orderClock+1000000*(X+1)^8

variable {p : ℕ} [Fact p.Prime] (P : Presentation p) (hp : 2 < p)
    (σ : Word) (hs : σ.length = 4*ell p) (J : Jacobian (quintic (parse p σ)))
include hp P hs in
theorem runPublic_ok {b : ℝ} (hg : goodCurve b _ J)
    {c : Fin (ell p) → ZMod p} (hc : coordinates J c) :
    let a := parse p σ
    ∃ B, generates J B ∧ BitEffect runPublic (inputs p σ)
      (atRest (params a++bank a J B)) (publicClock.eval (ell p)) := by
  let a := parse p σ
  obtain ⟨B,hB,he⟩ := prepareGenerator_ok P hp σ J hc
  refine ⟨B,hB,?_⟩
  have hh := ((prepare_ok hp σ hs).seq (primeInputs_ok hp σ)).seq he
  simp only [publicClock,eval_mul,eval_add,eval_one,eval_X,eval_ofNat,eval_pow,order_clock hp]
  exact (hh.seq (findOrder_ok hp a J B hg hB (params a))).seq (before_search hp a J B hg)

def queryFactor : ℕ := 175005+4*RootCode.cost+9*digitBound

theorem queryFactor_bound (p : ℕ) [Fact p.Prime] :
    175000*ell p^4 + (5+RootCode.calls p) + (2*ell p+1)*residueCalls p ≤
      queryFactor*ell p^4 := by
  have h : 0 < ell p := Nat.clog_pos (by decide) (Fact.out : p.Prime).one_lt
  have ht := Nat.pow_le_pow_right h (by decide : 3 ≤ 4)
  have hc := (RootCode.query_bound p).trans (Nat.mul_le_mul_left _ ht)
  have hb : 2*ell p+1 ≤ 3*ell p := by omega
  have hq : (2*ell p+1)*residueCalls p ≤ 9*digitBound*ell p^4 := by
    calc
      _ ≤ (3*ell p)*(3*ell p*(digitBound*ell p)) :=
        Nat.mul_le_mul hb (Nat.mul_le_mul_right _ hb)
      _ = 9*digitBound*ell p^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ht
  have := Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) (ell p)
  unfold queryFactor
  rw [add_mul (175005+4*RootCode.cost),add_mul (175005:ℕ)]
  omega

#print axioms runPublic_ok
#print axioms queryFactor_bound
end CDHDLog.Machine.Public.Explicit
