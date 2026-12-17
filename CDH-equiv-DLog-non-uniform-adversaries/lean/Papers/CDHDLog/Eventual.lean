import Exhaustion
import Reverse

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5. Reduction of the uniform theorem to sufficiently large primes.
-/
noncomputable section
namespace CDHDLog
open Machine Filter

/-- Only the eventual order quantifier differs from Forward. The program,
time polynomial and query constant are chosen before the prime. -/
def EventualForward : Prop :=
  ∃ (code : Program) (time : Polynomial ℕ) (C : ℕ),
    ∀ᶠ p : ℕ in atTop, p.Prime → ∃ σ : List Bool, σ.length ≤ 4 * ell p ∧
      ∀ (P : Presentation p) (a : ZMod p),
        solvesLog P code a σ (time.eval (ell p)) (C * ell p ^ 4)

/-- Extend a large-order program by a fixed exhaustive prefix. The prefix
always runs first, checking a bounded list of small exponents, starting at
zero. This works even if the large-order algorithm also needs empty advice. -/
theorem forward_of_eventual (h : EventualForward) : Forward := by
  obtain ⟨code,time,C,h⟩ := h
  obtain ⟨k,hk⟩ := eventually_atTop.1 h
  let front := enumeration k
  let all := prepend front code
  refine ⟨all,Polynomial.C front.length + time,C,?_⟩
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  have σspec : ∃ σ : List Bool, σ.length ≤ 4 * ell p ∧
      (k+2 < p → ∀ (P : Presentation p) (a : ZMod p),
        solvesLog P code a σ (time.eval (ell p)) (C * ell p ^ 4)) := by
    by_cases hlarge : k+2 < p
    · obtain ⟨σ,hs,hh⟩ := hk p (by omega) hp
      exact ⟨σ,hs,fun _ => hh⟩
    · exact ⟨[],Nat.zero_le _,fun h' => (hlarge h').elim⟩
  obtain ⟨σ,hσ,correct⟩ := σspec
  refine ⟨σ,hσ,?_⟩
  intro P a
  rw [Polynomial.eval_add,Polynomial.eval_C]
  have ha : At all 0 (enumeration k) := ⟨code.map (relocate front.length),rfl⟩
  rcases enumeration_run P a σ k ha with
    ⟨t,ht,u,hr,hu,hq,hb⟩ | ⟨hlarge,t,ht,hr⟩
  · exact ⟨u,pad P hr hu (ht.trans (Nat.le_add_right _ _)),hu,hq.le.trans (Nat.zero_le _),hb⟩
  · obtain ⟨u,he,hu,hq,hb⟩ := correct hlarge P a
    have hh : all[(moved front.length u).pc]? = some .halt := by
      change (prepend front code)[front.length+u.pc]? = _
      rw [fetch,hu]
      rfl
    have hm := move_run P front code (initial P a σ) (time.eval (ell p))
    change run P .forward code (initial P a σ) _ = some u at he
    rw [he,Option.map_some] at hm
    exact ⟨_,pad P (seq_run P hr hm) hh (Nat.add_le_add_right ht _),hh,hq,hb⟩

theorem eventual_iff_forward : EventualForward ↔ Forward := by
  refine ⟨forward_of_eventual,?_⟩
  rintro ⟨code,time,C,h⟩
  exact ⟨code,time,C,Eventually.of_forall h⟩

theorem theorem1_of_eventual (h : RiemannHypothesis → EventualForward) : Theorem1 :=
  ⟨fun rh => forward_of_eventual (h rh), Machine.reverse⟩

#print axioms forward_of_eventual
#print axioms theorem1_of_eventual
end CDHDLog
