import AdviceTest

/-! Finite advice synthesis for any bounded forward program. The public
time and query limits are parameters of the executable search. This is
exponential in the bit length of the order. Provisional, lean_coder. -/
namespace CDHDLog.Machine.Test

def candidates : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 =>
    let l := candidates n
    [] :: (l.map (false :: ·) ++ l.map (true :: ·))

theorem mem_candidates (σ : List Bool) (n : ℕ) :
    σ ∈ candidates n ↔ σ.length ≤ n := by
  induction n generalizing σ with
  | zero => simp [candidates]
  | succ n ih =>
    cases σ with
    | nil => simp [candidates]
    | cons b σ => cases b <;> simp [candidates,ih]

theorem length_candidates (n : ℕ) :
    (candidates n).length + 1 = 2^(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [candidates,List.length_cons,List.length_append,List.length_map,pow_succ _ (n+1)]
    omega

def search (code : Program) (p t d : ℕ) :=
  (candidates (4 * ell p)).find? (verify p code t d)

theorem search_sound {p : ℕ} [Fact p.Prime] {code : Program} {t d : ℕ} {σ : List Bool}
    (h : search code p t d = some σ) :
    σ.length ≤ 4 * ell p ∧ ∀ (P : Presentation p) (x : ZMod p), solvesLog P code x σ t d := by
  unfold search at h
  exact ⟨(mem_candidates ..).mp (List.mem_of_find?_eq_some h),
    fun P => (verify_iff P ..).mp (List.find?_some h)⟩

theorem search_iff {p : ℕ} [hp : Fact p.Prime] (code : Program) (t d : ℕ) :
    (search code p t d).isSome = true ↔
      ∃ σ : List Bool, σ.length ≤ 4 * ell p ∧
        ∀ (P : Presentation p) (x : ZMod p), solvesLog P code x σ t d := by
  rw [search,List.find?_isSome]
  simp only [mem_candidates]
  constructor
  · rintro ⟨σ,hs,h⟩
    exact ⟨σ,hs,fun P => (verify_iff P ..).mp h⟩
  · rintro ⟨σ,hs,h⟩
    exact ⟨σ,hs,(verify_iff (Circuits.semantic p hp.out) ..).mpr (h _)⟩

/-- All the choices of public words in Forward can be made by this one
finite algorithm. Its work is outside the clock of the advised program. -/
theorem forward_iff_search : Forward ↔
    ∃ (code : Program) (time : Polynomial ℕ) (C : ℕ),
      ∀ p : ℕ, p.Prime →
        (search code p (time.eval (ell p)) (C * ell p ^ 4)).isSome = true := by
  unfold Forward
  apply exists_congr
  intro code
  apply exists_congr
  intro time
  apply exists_congr
  intro C
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  have : Fact p.Prime := ⟨hp⟩
  exact (search_iff ..).symm

#print axioms search_sound
#print axioms forward_iff_search
end CDHDLog.Machine.Test
