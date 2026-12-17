import GeneratorFrame

/-! Full preparation for public order discovery. Input is exactly the
state reached by theorem1_of_primorial. No generator point or root bits
are supplied externally. -/
noncomputable section
namespace CDHDLog.Machine.Public.Explicit
open Bits Bits.Regs CantorCode Polynomial

def prepareGenerator := stageFrame.seq addCutoff

def generatorTime : Polynomial ℕ :=
  let n : Polynomial ℕ := X^2+2*X+1
  let rootCost := n*(C (rootTickCost+44*(5+1)+18)*(X+1)^3+12*n+2)+3+
    C (transferCost rootResult)*(X+1)^3
  let yCost := 1200*(X+1)+C (transferCost rootSeed)*(X+1)^3+500*(X+1)^3+rootCost
  let fillCost := 526000*(X+1)^4+yCost+(600*(X+1)+C (transferCost pointMap)*(X+1)^3)
  200*(X+1)+6*(X^4+1)^2+9+fillCost+(500*(X+1)^3+6*(X^4+1)^2+9)+
    (31000*(X+1)^3+12*(X^4+1)^2)

theorem generator_time (l : ℕ) :
    generatorTime.eval l = stageTime l + (31000*(l+1)^3+12*(l^4+1)^2) := by
  simp only [generatorTime,eval_add,eval_mul,eval_pow,eval_X,eval_one,eval_C,eval_ofNat,
    stageTime,fillTime,ordinateTime,rootTime]

variable {p : ℕ} [Fact p.Prime] (P : Presentation p) (hp : 2 < p)
    (σ : Word) (J : Jacobian (quintic (parse p σ))) {c : Fin (ell p) → ZMod p}
include hp P

theorem prepareGenerator_ok (hc : coordinates J c) :
    let := J.law
    let a := parse p σ
    ∃ B, generates J B ∧ BitEffect prepareGenerator (atRest (withPrimes p σ))
      (atRest ((ell p ^ 4).bits::(productAll p).bits::(frame (pack a B 0) ++ params a)))
      (generatorTime.eval (ell p)) := by
  let := J.law
  obtain ⟨B,hB,he⟩ := stageFrame_ok P hp (parse p σ) J hc
  refine ⟨B,hB,?_⟩
  rw [generator_time]
  exact he.seq (addCutoff_ok hp _ B 0)

#print axioms prepareGenerator_ok
end CDHDLog.Machine.Public.Explicit
