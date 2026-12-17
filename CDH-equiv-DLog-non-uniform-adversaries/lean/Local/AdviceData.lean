import AdvicePrefix

/-! A finite description, independent of the prime, supplies all
parameters of the public advice search. Provisional, lean_coder. -/
namespace CDHDLog.Machine.Test
open Public Public.Explicit

/-- All fields are finite data. A time term (i,a) stands for a·n^i. -/
structure Data where
  code : Program
  terms : List (ℕ × ℕ)
  factor : ℕ

def cost (terms : List (ℕ × ℕ)) (n : ℕ) :=
  (terms.map fun z => z.2 * n^z.1).sum

def Data.generate (D : Data) (p : ℕ) :=
  search D.code p (cost D.terms (ell p)) (D.factor * ell p ^ 4)

theorem terms_of_polynomial (P : Polynomial ℕ) :
    ∃ l, ∀ n : ℕ, cost l n = P.eval n := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨l,hl⟩ := hp
    obtain ⟨m,hm⟩ := hq
    refine ⟨l++m,fun n => ?_⟩
    rw [Polynomial.eval_add,← hl,← hm]
    simp [cost]
  | monomial i a => exact ⟨[(i,a)],fun n => by simp [cost]⟩

/-- The order alone varies at run time. Extracting the particular finite
data from the existing noncomputable compiler is a separate task. -/
theorem finite_data : ∃ D : Data, ∀ p : ℕ, D.generate p = synthesize p := by
  obtain ⟨l,hl⟩ := terms_of_polynomial fullClock
  exact ⟨⟨assemble runAll.close,l,queryFactor⟩,fun p => by simp [Data.generate,hl,synthesize]⟩

theorem generate_of_forward (h : Forward) :
    ∃ (D : Data) (time : Polynomial ℕ), (∀ n, cost D.terms n = time.eval n) ∧
      ∀ p : ℕ, p.Prime → ∃ σ, D.generate p = some σ ∧ σ.length ≤ 4 * ell p ∧
        ∀ (P : Presentation p) (x : ZMod p),
          solvesLog P D.code x σ (time.eval (ell p)) (D.factor * ell p ^ 4) := by
  obtain ⟨code,time,C,ok⟩ := forward_iff_search.mp h
  obtain ⟨l,hl⟩ := terms_of_polynomial time
  refine ⟨⟨code,l,C⟩,time,hl,?_⟩
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨σ,hs⟩ := Option.isSome_iff_exists.mp (ok p hp)
  exact ⟨σ,by simpa only [Data.generate,hl] using hs,search_sound hs⟩

#print axioms finite_data
#print axioms generate_of_forward
end CDHDLog.Machine.Test
