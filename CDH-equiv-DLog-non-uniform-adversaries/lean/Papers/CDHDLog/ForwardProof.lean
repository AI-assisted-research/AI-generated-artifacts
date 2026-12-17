import Scaling
import Normalization
import Elementary
import Eventual

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
pp. 2–8. Connect the verified parameter transport, algebraic recovery,
and finite-prime extension. Each remaining dependency is a hypothesis.
In particular, this file does not supply a machine compiler.
-/
noncomputable section
namespace CDHDLog
open Circuits Filter Machine

/-- The classes and greedy list are mathematical witnesses. The machine is
given only the four coefficients in σ, the order, generator and challenge. -/
def AdviceModels (b : ℝ) : Prop :=
  ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
    ∃ σ : Bits, σ.length = 4 * ell p ∧
      let f := quintic (parse p σ)
      ∃ (J : Jacobian f) (c : Fin (ell p) → ZMod p),
        goodCurve b f J ∧ (∀ d, greedy f d → d = c) ∧ coordinates J c

theorem advice_models (rh : RiemannHypothesis) (an : Proposition2) (lpp : LPP)
    (est : CharacterEstimates) : ∃ b, 0 < b ∧ AdviceModels b := by
  obtain ⟨b,hb,h⟩ := recovery rh an lpp normalize_quintic est scale_transport
  refine ⟨b,hb,?_⟩
  filter_upwards [h] with p hp
  intro inst
  obtain ⟨σ,hs,J,c,hg,hu,hc,_⟩ := hp
  exact ⟨σ,hs,J,c,hg,hu,hc⟩

/-- Exact algebraic recovery after discharging both changes of variables
and supplying the character estimates from the elementary argument. -/
theorem algebraic_recovery (rh : RiemannHypothesis) (an : Proposition2)
    (lpp : LPP) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      ∃ σ : Bits, σ.length = 4 * ell p ∧
        let f := quintic (parse p σ)
        ∃ (J : Jacobian f) (c : Fin (ell p) → ZMod p),
          goodCurve b f J ∧ (∀ d, greedy f d → d = c) ∧
          ∃ hc : coordinates J c, ∀ P : Presentation p,
            let r := Implicit.root P (f.eval 0)
            let hr := Implicit.root_correct P (f.eval 0) hc.2.2.2.2.1
            ∀ x : ZMod p, recover J (affine f 1 (r (f.eval 1)) (hr _ hc.2.2.1)) c r x = x :=
  recovery rh an lpp normalize_quintic character_estimates scale_transport

/-- Open implementation obligation for §5. It specifies a single program
simulating the algebraic output on valid advice. Neither the group law
witness nor the hidden scalar x is present on a bit tape. -/
def ImplementsRecovery : Prop :=
  ∀ b : ℝ, 0 < b → ∃ (code : Program) (time : Polynomial ℕ) (C : ℕ),
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∀ σ : Bits, σ.length = 4 * ell p →
      let f := quintic (parse p σ)
      ∀ (J : Jacobian f) (c : Fin (ell p) → ZMod p),
        goodCurve b f J → ∀ hc : coordinates J c, ∀ (P : Presentation p) (x : ZMod p),
          let r := Implicit.root P (f.eval 0)
          let hr := Implicit.root_correct P (f.eval 0) hc.2.2.2.2.1
          let z := recover J (affine f 1 (r (f.eval 1)) (hr _ hc.2.2.1)) c r x
          ∃ s, run P .forward code (initial P x σ) (time.eval (ell p)) = some s ∧
            code[s.pc]? = some .halt ∧ s.queries ≤ C * ell p ^ 4 ∧ s.bits 3 = z.val.bits

theorem forward_from_models {b : ℝ} (hb : 0 < b) (models : AdviceModels b)
    (impl : ImplementsRecovery) : Forward := by
  obtain ⟨code,time,C,h⟩ := impl b hb
  apply forward_of_eventual
  refine ⟨code,time,C,?_⟩
  filter_upwards [models,h] with p hm hc
  intro hp
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨σ,hs,J,c,hg,_,ht⟩ := hm
  refine ⟨σ,hs.le,?_⟩
  intro P x
  obtain ⟨s,hr,hh,hq,out⟩ := hc σ hs J c hg ht P x
  have he := recover_correct J hg c ht _ (Implicit.root_correct P _ ht.2.2.2.2.1) x
  rw [he] at out
  exact ⟨s,hr,hh,hq,out⟩

/-- Theorem 1 conditional on precisely the remaining analytic, geometric
and implementation inputs. RH is the forward antecedent
already present in Theorem1. -/
theorem theorem1_from_inputs (an : Proposition2) (lpp : LPP)
    (impl : ImplementsRecovery) : Theorem1 := by
  refine ⟨fun rh => ?_,Machine.reverse⟩
  obtain ⟨b,hb,hm⟩ := advice_models rh an lpp character_estimates
  exact forward_from_models hb hm impl

#print axioms algebraic_recovery
#print axioms theorem1_from_inputs
end CDHDLog
