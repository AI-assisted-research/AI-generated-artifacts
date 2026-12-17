import MachineProof

/-! The exact four-field-element advice statement, including the
exceptional primes. The finite prefix argument specializes Eventual.lean
to fixed-width encodings and the actual recovery program. Provisional,
lean_coder. -/
noncomputable section
namespace CDHDLog
open Filter Machine Machine.Public Machine.Public.Explicit

/-- One code, polynomial and query factor for all prime orders.
For each p the same four elements work for all groups, generators
and challenges. Small primes use four zeros. -/
def FourElements : Prop :=
  ∃ (code : Program) (time : Polynomial ℕ) (C : ℕ),
    ∀ p : ℕ, p.Prime → ∃ a : Fin 4 → ZMod p,
      (advice a).length = 4 * ell p ∧
        ∀ (P : Presentation p) (x : ZMod p),
          solvesLog P code x (advice a) (time.eval (ell p)) (C * ell p ^ 4)

theorem FourElements.forward (h : FourElements) : Forward := by
  obtain ⟨code,time,C,h⟩ := h
  refine ⟨code,time,C,fun p hp => ?_⟩
  obtain ⟨a,hs,ha⟩ := h p hp
  exact ⟨advice a,hs.le,ha⟩

namespace Advised
def code (k : ℕ) := prepend (enumeration k) (assemble runAll.close)
def clock (k : ℕ) := Polynomial.C (enumeration k).length + fullClock

/-- The only condition on the four words for the large-prime branch.
The Jacobian and the covering sequence are mathematical witnesses. -/
def Valid {p : ℕ} [Fact p.Prime] (a : Fin 4 → ZMod p) :=
  ∃ (b : ℝ) (J : Jacobian (quintic a)) (c : Fin (ell p) → ZMod p),
    goodCurve b _ J ∧ coordinates J c

theorem suffix {p : ℕ} [Fact p.Prime] (hp : 2 < p) (ho : outerCount p < p)
    (a : Fin 4 → ZMod p) (ha : Valid a) (P : Presentation p) (x : ZMod p) :
    solvesLog P (assemble runAll.close) x (advice a) (fullClock.eval (ell p))
      (queryFactor * ell p ^ 4) := by
  obtain ⟨b,J,c,hg,hc⟩ := ha
  have H : ∃ J : Jacobian (quintic (parse p (advice a))), goodCurve b _ J ∧ coordinates J c := by
    rw [parse_advice]
    exact ⟨J,hg,hc⟩
  obtain ⟨J',hg',hc'⟩ := H
  obtain ⟨u,hr,hu,hq,hb⟩ := (runAll_ok P hp ho _ (advice_length a) J' hg' hc' x).sound 0
  exact ⟨u,hr,hu,by simpa only [Frame.atPc,zero_add] using hq,hb⟩

theorem correct {p : ℕ} [Fact p.Prime] (k : ℕ) (a : Fin 4 → ZMod p)
    (h : k+2 < p → outerCount p < p ∧ Valid a) (P : Presentation p) (x : ZMod p) :
    solvesLog P (code k) x (advice a) ((clock k).eval (ell p)) (queryFactor * ell p ^ 4) := by
  let body := assemble runAll.close
  let front := enumeration k
  rw [clock,Polynomial.eval_add,Polynomial.eval_C]
  have ha : At (code k) 0 (enumeration k) := ⟨body.map (relocate front.length),rfl⟩
  rcases enumeration_run P x (advice a) k ha with
    ⟨t,ht,u,hr,hu,hq,hb⟩ | ⟨hlarge,t,ht,hr⟩
  · exact ⟨u,pad P hr hu (ht.trans (Nat.le_add_right _ _)),hu,hq.le.trans (Nat.zero_le _),hb⟩
  · obtain ⟨ho,hv⟩ := h hlarge
    obtain ⟨u,he,hu,hq,hb⟩ := suffix (by omega) ho a hv P x
    have hh : (code k)[(moved front.length u).pc]? = some .halt := by
      change (prepend front body)[front.length+u.pc]? = _
      rw [fetch,show body[u.pc]? = some .halt from hu]
      rfl
    have hm := move_run P front body (initial P x (advice a)) (fullClock.eval (ell p))
    change run P .forward body (initial P x (advice a)) _ = some u at he
    rw [he,Option.map_some] at hm
    exact ⟨_,pad P (seq_run P hr hm) hh (Nat.add_le_add_right ht _),hh,hq,hb⟩

def Available : Prop :=
  ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∃ a : Fin 4 → ZMod p, Valid a

theorem all_orders (h : Available) :
    ∃ k : ℕ, ∀ p : ℕ, p.Prime → ∃ a : Fin 4 → ZMod p,
      (p ≤ k+2 → a = 0) ∧ (advice a).length = 4 * ell p ∧
        ∀ (P : Presentation p) (x : ZMod p),
          solvesLog P (code k) x (advice a) ((clock k).eval (ell p)) (queryFactor * ell p ^ 4) := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (eventually_outer.and h)
  refine ⟨k,fun p hp => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  by_cases hb : k+2 < p
  · obtain ⟨ho,hv⟩ := hk p (by omega)
    obtain ⟨a,ha⟩ := hv
    exact ⟨a,fun e => (hb.not_ge e).elim,advice_length a,correct k a (fun _ => ⟨ho,ha⟩)⟩
  · exact ⟨0,fun _ => rfl,advice_length _,correct k _ (fun e => (hb e).elim)⟩

theorem four (h : Available) : FourElements := by
  obtain ⟨k,hk⟩ := all_orders h
  refine ⟨code k,clock k,queryFactor,fun p hp => ?_⟩
  obtain ⟨a,_,hs,ha⟩ := hk p hp
  exact ⟨a,hs,ha⟩

theorem available (h : Corollary4) (rh : RiemannHypothesis) : Available := by
  obtain ⟨b,hb,ha⟩ := proposition2 rh
  have h7 := proposition7_of_inputs h character_estimates scale_transport
  filter_upwards [h7 b hb ha] with p hp
  intro inst
  obtain ⟨a,J,hg,c,hc⟩ := hp
  exact ⟨a,b,J,c,hg,hc⟩

#print axioms correct
#print axioms all_orders
#print axioms four
#print axioms available
end Advised
end CDHDLog
