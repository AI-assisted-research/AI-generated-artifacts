import ForwardProof
import SchedulerSound
import SinglePrime

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§§3–5. The public scheduling obligation uses finite lists of source commands,
with no access to the field representation of the challenge. This is a
sufficient route to the implementation premise of ForwardProof.
-/
noncomputable section
namespace CDHDLog
open Circuits Filter Machine Machine.Public

def SchedulesRecovery : Prop :=
  ∀ b : ℝ, 0 < b → ∃ (s : Schedule) (time : Polynomial ℕ) (C : ℕ),
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∀ σ : Bits, σ.length = 4 * ell p →
      let f := quintic (parse p σ)
      ∀ (J : Jacobian f) (c : Fin (ell p) → ZMod p),
        goodCurve b f J → coordinates J c → ∀ (P : Presentation p) (x : ZMod p),
          Exec P s x.val.bits 0 ⟨inputs p σ,[P.g,P.label x],[]⟩
            (time.eval (ell p)) (C * ell p ^ 4)

theorem implements_of_schedule (sched : SchedulesRecovery) : ImplementsRecovery := by
  intro b hb
  obtain ⟨s,time,C,h⟩ := sched b hb
  refine ⟨assemble s,time,C,?_⟩
  filter_upwards [h] with p hp
  intro inst σ hs f J c hg hc P x
  have he := hp σ hs J c hg hc P x
  obtain ⟨z,hr,hh,hq,ho⟩ := he.sound 0
  have hc' := recover_correct J hg c hc _ (Implicit.root_correct P _ hc.2.2.2.2.1) x
  dsimp only
  rw [hc']
  exact ⟨z,hr,hh,by simpa only [Frame.atPc,zero_add] using hq,ho⟩

theorem theorem1_of_strip (an : LocalMass.FixedStrip) (lpp : LPP)
    (sched : SchedulesRecovery) : Theorem1 :=
  theorem1_from_inputs (LocalMass.proposition2_of_strip an) lpp (implements_of_schedule sched)

theorem theorem1_of_lemma3 (an : Lemma3) (lpp : LPP) (sched : SchedulesRecovery) : Theorem1 :=
  theorem1_of_strip (LocalMass.strip_of_lemma3 an) lpp sched

#print axioms implements_of_schedule
#print axioms theorem1_of_strip
#print axioms theorem1_of_lemma3
end CDHDLog
