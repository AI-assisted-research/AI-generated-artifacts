import GeneratorInputs

/-! Emit the top canonical word on the raw output stack. The other
registers are erased with their transition costs included. -/
noncomputable section
namespace CDHDLog.Machine.Public.Explicit
open Bits Bits.Regs

def unwrap := ((pop 3 0).seq (move 0 1)).seq (move 1 3)

theorem unwrap_ok (a : Word) :
    BitEffect unwrap (atRest [a]) (words [] [] [] a) (7*a.length+5) := by
  have h₁ := reverse_into (i:=0) (j:=1) (by decide) (words [] [] [] []) a []
  have h₂ := reverse_into (i:=1) (j:=3) (by decide) (words [] [] [] []) a.reverse []
  rw [pair,set0,set1,pair,set0,set1,List.append_nil] at h₁
  rw [pair,set1,set3,pair,set1,set3,List.reverse_reverse,List.append_nil,List.length_reverse] at h₂
  exact (((read0 a [] [] []).seq h₁).seq h₂).mono (by omega)

def emitResult := (cut 1 9).seq unwrap

variable {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (a : Fin 4 → ZMod p) (x : ZMod p)
include hp

theorem emitResult_ok :
    BitEffect emitResult (atRest (word x::p.bits::params a))
      (words [] [] [] x.val.bits) (140*(ell p+1)^2) := by
  have hc := cut_ok [word x] (p.bits::params a) []
  rw [List.length_cons,List.length_cons,params_length,List.append_nil,List.append_nil] at hc
  apply (hc.seq (unwrap_ok (word x))).mono
  simp only [load,order_length hp]
  have := (word_bound x).trans_eq (order_length hp)
  nlinarith [params_load hp a]

#print axioms emitResult_ok
end CDHDLog.Machine.Public.Explicit
