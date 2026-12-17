import MainReduction
import Prepare

/-! Discharge the initial bit parsing part of the scheduling obligation.
The remainder can use the canonical prepared registers. -/
noncomputable section
namespace CDHDLog
open Circuits Filter Machine Machine.Public Machine.Public.Bits.Regs

def PreparedRecovery : Prop :=
  ∀ b : ℝ, 0 < b → ∃ (code : Fragment) (time : Polynomial ℕ) (C : ℕ),
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∀ σ : Bits, σ.length = 4 * ell p →
      let f := quintic (parse p σ)
      ∀ (J : Jacobian f) (c : Fin (ell p) → ZMod p),
        goodCurve b f J → coordinates J c → ∀ (P : Presentation p) (x : ZMod p),
          ∃ y : Frame P.G, y.bits 3 = x.val.bits ∧
            Effect P code ⟨atRest (publicInputs p σ),[P.g,P.label x],[]⟩ y
              (time.eval (ell p)) (C * ell p ^ 4)

theorem schedules_of_prepared (h : PreparedRecovery) : SchedulesRecovery := by
  intro b hb
  obtain ⟨code,time,C,he⟩ := h b hb
  refine ⟨(prepare.seq code).close,Polynomial.C 7400 * (Polynomial.X + 1)^2 + time,C,?_⟩
  filter_upwards [he,eventually_gt_atTop 2] with p hp hp'
  intro inst σ hs f J c hg hc P x
  obtain ⟨y,hy,hr⟩ := hp σ hs J c hg hc P x
  have ht := ((prepare_ok hp' σ hs p P [P.g,P.label x] []).seq hr).close
  rw [hy,zero_add] at ht
  simpa only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_one] using ht

theorem theorem1_of_prepared (lpp : LPP) (h : PreparedRecovery) : Theorem1 :=
  theorem1_of_schedule lpp (schedules_of_prepared h)

#print axioms theorem1_of_prepared
end CDHDLog
