import MachineProof

/-!
Provisional supplement by lean_coder. The framed execution and bounded
prefix arguments are adapted from the local RunAll and Eventual proofs
at the revisions recorded in RepositoryNotes.md. This gives a sufficient
condition for a stronger, empty-advice version of Forward.
-/
noncomputable section
namespace CDHDLog
open Machine Machine.Public Machine.Public.Explicit Filter

def EmptyAdvice : Prop :=
  ∃ (code : Program) (time : Polynomial ℕ) (C : ℕ),
    ∀ p : ℕ, p.Prime → ∀ (P : Presentation p) (x : ZMod p),
      solvesLog P code x [] (time.eval (ell p)) (C * ell p ^ 4)

/-- Generate the four coefficients starting with the order alone. All
other bit tapes must be restored. J and the greedy list are witnesses
in the proof only. The cost is charged in the original machine model. -/
def GeneratesAdvice : Prop :=
  ∃ (gen : Fragment) (clock : Polynomial ℕ),
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      ∃ (a : Fin 4 → ZMod p), BitEffect gen (inputs p []) (inputs p (advice a))
        (clock.eval (ell p)) ∧ ∃ (b : ℝ) (J : Jacobian (quintic a)) (c : Fin (ell p) → ZMod p),
          goodCurve b _ J ∧ coordinates J c

namespace Machine.Public.Explicit
open Bits Bits.Regs Polynomial Labels
open scoped Classical
variable {p : ℕ} [Fact p.Prime] (P : Presentation p)
variable (hp : 2 < p) (hP : outerCount p < p) (σ : Word) (hs : σ.length = 4*ell p)
    (J : Jacobian (quintic (parse p σ)))
include hp hP hs in
theorem run_after {b : ℝ} (hg : goodCurve b _ J)
    {c : Fin (ell p) → ZMod p} (hc : coordinates J c) (x : ZMod p)
    {gen : Fragment} {t : ℕ} (hgen : BitEffect gen (inputs p []) (inputs p σ) t) :
    solvesLog P (assemble (gen.seq runAll).close) x [] (t + fullClock.eval (ell p))
      (queryFactor*ell p^4) := by
  let bs := inputs p σ
  have hh : ∃ z : Frame P.G, z.bits 3 = x.val.bits ∧
      Framed P (if P.label x=P.label 0 then pass 0 else clean.seq runNonzero)
        ⟨bs,[P.label x,P.label 0,P.g,P.label x],[]⟩ z
        (8+nonzeroClock.eval (ell p)) (queryFactor*ell p^4) := by
    simp only [P.label.injective.eq_iff]
    by_cases hx : x = 0
    · subst x
      rw [ite_eq_left rfl]
      have he := Framed.bit (P := P) (pass_ok bs 0) [P.label 0,P.label 0,P.g,P.label 0] []
      exact ⟨_,by rw [ZMod.val_zero]; rfl,he.mono (by omega) (Nat.zero_le _)⟩
    · rw [ite_eq_right hx]
      obtain ⟨_,he⟩ := runNonzero_ok P hp hP σ hs J hg hc x hx
      have h := (remove_prefix P bs x).seq he
      rw [zero_add] at h
      exact ⟨_,rfl,h⟩
  obtain ⟨z,hz,h⟩ := hh
  have he := (prefix_ok P bs x).seq (framed_equal P bs _ _ _ _ h)
  have hfull := ((Framed.bit hgen [P.g,P.label x] []).seq he).close
  rw [hz,zero_add,zero_add] at hfull
  obtain ⟨u,hr,hu,hq,hb⟩ := hfull.sound 0
  simp only [fullClock,eval_add,eval_one,eval_ofNat]
  exact ⟨u,hr,hu,by simpa only [Frame.atPc,zero_add] using hq,hb⟩

end Machine.Public.Explicit

theorem empty_of_eventual (code : Program) (time : Polynomial ℕ) (C : ℕ)
    (h : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∀ (P : Presentation p) (a : ZMod p),
      solvesLog P code a [] (time.eval (ell p)) (C * ell p ^ 4)) : EmptyAdvice := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 h
  let front := enumeration k
  let all := prepend front code
  refine ⟨all,Polynomial.C front.length + time,C,?_⟩
  intro p hp P a
  have : Fact p.Prime := ⟨hp⟩
  rw [Polynomial.eval_add,Polynomial.eval_C]
  have ha : At all 0 (enumeration k) := ⟨code.map (relocate front.length),rfl⟩
  rcases enumeration_run P a [] k ha with
    ⟨t,ht,u,hr,hu,hq,hb⟩ | ⟨hlarge,t,ht,hr⟩
  · exact ⟨u,pad P hr hu (ht.trans (Nat.le_add_right _ _)),hu,hq.le.trans (Nat.zero_le _),hb⟩
  · obtain ⟨u,he,hu,hq,hb⟩ := hk p (by omega) P a
    have hh : all[(moved front.length u).pc]? = some .halt := by
      change (prepend front code)[front.length+u.pc]? = _
      rw [fetch,hu]
      rfl
    have hm := move_run P front code (initial P a []) (time.eval (ell p))
    change run P .forward code (initial P a []) _ = some u at he
    rw [he,Option.map_some] at hm
    exact ⟨_,pad P (seq_run P hr hm) hh (Nat.add_le_add_right ht _),hh,hq,hb⟩

theorem uniform_of_generator (h : GeneratesAdvice) : EmptyAdvice := by
  obtain ⟨gen,clock,hg⟩ := h
  apply empty_of_eventual (assemble (gen.seq runAll).close) (clock + fullClock) queryFactor
  filter_upwards [hg,eventually_gt_atTop 2,eventually_outer] with p h hp' ho
  intro inst P a
  obtain ⟨u,hu,b,J,c,hb,hc⟩ := h
  have H : ∃ J : Jacobian (quintic (parse p (advice u))), goodCurve b _ J ∧ coordinates J c := by
    rw [parse_advice]
    exact ⟨J,hb,hc⟩
  obtain ⟨J',hb',hc'⟩ := H
  rw [Polynomial.eval_add]
  exact run_after P hp' ho _ (advice_length u) J' hb' hc' a hu

theorem EmptyAdvice.forward (h : EmptyAdvice) : Forward := by
  obtain ⟨code,time,C,ok⟩ := h
  exact ⟨code,time,C,fun p hp => ⟨[],Nat.zero_le _,ok p hp⟩⟩

theorem theorem1_of_generator (h : RiemannHypothesis → GeneratesAdvice) : Theorem1 :=
  ⟨fun rh => (uniform_of_generator (h rh)).forward, Machine.reverse⟩

#print axioms uniform_of_generator
#print axioms theorem1_of_generator
end CDHDLog
