import ThetaSpectrum
import FourSearch
import Consequences
import PresentationAudit

/-! The nonuniform CDH–DLog result with four field elements of advice.
The Riemann hypothesis occurs only as in the original statement.
No distribution or geometric realization hypothesis is needed. -/
namespace CDHDLog

theorem corollary4 : Corollary4 :=
  Spectrum.corollary4_of_sparse Spectrum.sparse

theorem proposition7 : Proposition7 :=
  proposition7_of_inputs corollary4 character_estimates scale_transport

theorem Spectrum.hit (rh : RiemannHypothesis) : Spectrum.Hit :=
  Spectrum.hit_of_corollary4 corollary4 rh

open Machine in
/-- One fixed cutoff and the actual recovery program work for all primes.
For every prime in the finite prefix the four elements may be zero. -/
theorem advised_all_primes (rh : _root_.RiemannHypothesis) :
    ∃ k : ℕ, ∀ p : ℕ, p.Prime → ∃ a : Fin 4 → ZMod p,
      (p ≤ k+2 → a = 0) ∧ (advice a).length = 4 * ell p ∧
        ∀ (P : Presentation p) (x : ZMod p),
          solvesLog P (Advised.code k) x (advice a) ((Advised.clock k).eval (ell p))
            (Public.Explicit.queryFactor * ell p ^ 4) :=
  Advised.all_orders (Advised.available CDHDLog.corollary4 rh)

theorem four_elements (rh : RiemannHypothesis) : FourElements :=
  Spectrum.four_of_hit (Spectrum.hit rh)

/-- The order alone determines the advice. It is chosen before the
finite cyclic group, its generator, and the unknown exponent. -/
theorem four_on_cyclic (rh : RiemannHypothesis) :
    ∃ (code : Machine.Program) (time : Polynomial ℕ) (C : ℕ),
      ∀ p : ℕ, ∀ hp : p.Prime, ∃ a : Fin 4 → ZMod p, (advice a).length = 4 * ell p ∧
        ∀ (G : Type) [Group G] [Finite G] (g : G) (hG : Nat.card G = p)
          (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (x : ZMod p),
          Machine.solvesLog (Presentation.ofCyclic g hp hG hg) code x (advice a)
            (time.eval (ell p)) (C * ell p ^ 4) := by
  obtain ⟨code,time,C,h⟩ := four_elements rh
  refine ⟨code,time,C,fun p hp => ?_⟩
  obtain ⟨a,hs,ha⟩ := h p hp
  exact ⟨a,hs,fun G _ _ g hG hg x => ha _ x⟩

theorem forward (rh : RiemannHypothesis) : Forward :=
  (four_elements rh).forward

theorem theorem1 : Theorem1 := ⟨forward,Machine.reverse⟩

open Circuits

/-- The selected four words work for every group presentation and
challenge at the given prime. Selection takes place offline. -/
theorem nonuniform (rh : RiemannHypothesis) :
    FourElements ∧ Machine.Test.Selected ∧ Reverse ∧
    (∀ F, Efficient F → LogFromCDH F ∧ CDHFromLog F) ∧
    (∀ F, Canonical F →
      (∀ μ : ∀ n, Law (F n), breaks F μ cdhSuccess ↔ breaks F μ logSuccess) ∧ fixedGroup F) :=
  ⟨four_elements rh,Machine.Test.selected_iff.mpr (four_elements rh),Machine.reverse,
    corollary8 (forward rh),theorem10 (forward rh)⟩

namespace Machine.Test
open Filter

/-- The finite public search succeeds. Its time is outside the clock
in Theorem 1. -/
theorem synthesis (rh : RiemannHypothesis) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∃ σ, synthesize p = some σ ∧
      σ.length ≤ 4 * ell p ∧ accepts p σ = true :=
  synthesis_of_corollary4 corollary4 rh

/-- A polynomial-time public computation of the selected word would
suffice for a stronger, empty-advice version of the reduction. -/
theorem uniform_of_producer (rh : RiemannHypothesis) (gen : Program) (clock : Polynomial ℕ)
    (hg : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ σ, synthesize p = some σ →
      produce gen 0 (inputs p []) (clock.eval (ell p)) = some (inputs p σ)) : EmptyAdvice := by
  apply uniform_of_accepted gen clock
  filter_upwards [synthesis rh,hg] with p hs hp
  intro hprime
  obtain ⟨σ,he,_,hv⟩ := hs hprime
  exact ⟨σ,hp hprime σ he,hv⟩

#print axioms synthesis
#print axioms uniform_of_producer
end Machine.Test

#print axioms corollary4
#print axioms proposition7
#print axioms Spectrum.hit
#print axioms advised_all_primes
#print axioms four_elements
#print axioms four_on_cyclic
#print axioms forward
#print axioms theorem1
#print axioms nonuniform
end CDHDLog
