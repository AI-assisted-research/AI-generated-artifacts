import AdviceSearch
import UniformReduction

/-! Synthesis as a public bit computation. A generator may output any
word accepted by the finite test. No geometric witnesses enter this
criterion. Provisional supplement by lean_coder. -/
namespace CDHDLog.Machine.Test
open Public Public.Explicit Filter

/-- Only put and read may execute. The sole successful exit is at the
address immediately after the prefix, with any remaining fuel unused. -/
def produce (gen : Program) (i : ℕ) (s : Stacks) : ℕ → Option Stacks
  | 0 => if i = gen.length then some s else none
  | t+1 =>
    if i = gen.length then some s else
    match gen[i]? with
    | some (.put r b j) => produce gen j (Function.update s r (b :: s r)) t
    | some (.read r e z o) =>
      match s r with
      | [] => produce gen e s t
      | b::bs => produce gen (if b then o else z) (Function.update s r bs) t
    | _ => none

variable {p : ℕ} (P : Presentation p)

private theorem installed {gen : Program} (code : Program) {i : ℕ} {a : Instruction}
    (h : gen[i]? = some a) : (prepend gen code)[i]? = some a := by
  have hi : i < gen.length := (List.getElem?_eq_some_iff.mp h).choose
  rwa [prepend,List.getElem?_append_left hi]

theorem produce_run (gen code : Program) (x : ZMod p) (i : ℕ) (s u : Stacks) (t : ℕ)
    (h : produce gen i s t = some u) :
    ∃ k ≤ t, run P .forward (prepend gen code)
      {pc := i, bits := s, main := [P.g,P.label x]} k =
        some {pc := gen.length, bits := u, main := [P.g,P.label x]} := by
  induction t generalizing i s with
  | zero =>
    simp [produce] at h
    exact ⟨0,le_rfl,by rw [h.1,h.2]; rfl⟩
  | succ t ih =>
    rw [produce] at h
    split at h
    · next he =>
      cases h
      exact ⟨0,Nat.zero_le _,by rw [he]; rfl⟩
    have nextStep (j : ℕ) (v : Stacks) (hv : produce gen j v t = some u)
        (he : step P .forward (prepend gen code)
          {pc := i, bits := s, main := [P.g,P.label x]} =
          some {pc := j, bits := v, main := [P.g,P.label x]}) :
        ∃ k ≤ t+1, run P .forward (prepend gen code)
          {pc := i, bits := s, main := [P.g,P.label x]} k =
          some {pc := gen.length, bits := u, main := [P.g,P.label x]} := by
      obtain ⟨k,hk,hk'⟩ := ih j v hv
      exact ⟨1+k,by omega,seq_run P (i := 1) he hk'⟩
    split at h
    · next r b j hc =>
      apply nextStep _ _ h
      simp only [step,installed code hc,Bind.bind,Option.bind,pure]
    · next r e z o hc =>
      split at h <;> rename_i hs <;> apply nextStep _ _ h <;>
        simp only [step,installed code hc,hs,Bind.bind,Option.bind,pure]
    · contradiction

variable [Fact p.Prime]

theorem compose {gen code : Program} {σ : List Bool} {k t d : ℕ}
    (hg : produce gen 0 (inputs p []) k = some (inputs p σ))
    (hv : verify p code t d σ = true) (x : ZMod p) :
    solvesLog P (prepend gen code) x [] (k+t) d := by
  obtain ⟨n,hn,hr⟩ := produce_run P gen code x _ _ _ _ hg
  obtain ⟨u,he,hu,hq,hb⟩ := (verify_iff P ..).mp hv x
  have hh : (prepend gen code)[(moved gen.length u).pc]? = some .halt := by
    change (prepend gen code)[gen.length+u.pc]? = _
    rw [fetch,hu]
    rfl
  have hm := move_run P gen code (initial P x σ) t
  change run P .forward code (initial P x σ) _ = some u at he
  rw [he,Option.map_some] at hm
  exact ⟨_,pad P (seq_run P hr hm) hh (Nat.add_le_add_right hn _),hh,hq,hb⟩

/-- The test is a proof obligation on the output. Only the producer and
the advised program are executed on the challenge. -/
theorem uniform_of_verified (gen code : Program) (clock time : Polynomial ℕ) (C : ℕ)
    (h : ∀ᶠ p : ℕ in atTop, p.Prime → ∃ σ,
      produce gen 0 (inputs p []) (clock.eval (ell p)) = some (inputs p σ) ∧
        verify p code (time.eval (ell p)) (C * ell p ^ 4) σ = true) : EmptyAdvice := by
  apply empty_of_eventual (prepend gen code) (clock + time) C
  filter_upwards [h] with p hp
  intro inst P x
  obtain ⟨σ,hσ,hv⟩ := hp inst.out
  rw [Polynomial.eval_add]
  exact compose P hσ hv x

/-- One fixed target for public synthesis, with the original time and
query bounds. Eventual nonemptiness follows from the advised proof. -/
noncomputable def accepts (p : ℕ) (σ : List Bool) :=
  verify p (assemble runAll.close) (fullClock.eval (ell p)) (queryFactor * ell p ^ 4) σ

theorem accepts_of_models {b : ℝ} (h : AdviceModels b) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∃ σ : List Bool,
      σ.length = 4 * ell p ∧ accepts p σ = true := by
  filter_upwards [h,eventually_gt_atTop 2,eventually_outer] with p hm hp ho
  intro hprime
  have : Fact p.Prime := ⟨hprime⟩
  let P := Circuits.semantic p hprime
  obtain ⟨σ,hs,J,c,hg,_,hc⟩ := hm
  refine ⟨σ,hs,(verify_iff P ..).mpr ?_⟩
  intro x
  obtain ⟨u,hr,hu,hq,hb⟩ := (runAll_ok P hp ho σ hs J hg hc x).sound 0
  exact ⟨u,hr,hu,by simpa only [Frame.atPc,zero_add] using hq,hb⟩

theorem uniform_of_accepted (gen : Program) (clock : Polynomial ℕ)
    (h : ∀ᶠ p : ℕ in atTop, p.Prime → ∃ σ,
      produce gen 0 (inputs p []) (clock.eval (ell p)) = some (inputs p σ) ∧
        accepts p σ = true) : EmptyAdvice :=
  uniform_of_verified gen (assemble runAll.close) clock fullClock queryFactor h

noncomputable section
/-- All inputs to search are public. This specializes the general
bounded search to the actual compiled recovery program and its budgets. -/
def synthesize (p : ℕ) :=
  search (assemble runAll.close) p (fullClock.eval (ell p)) (queryFactor * ell p ^ 4)

theorem synthesis_of_corollary4 (hc : Corollary4) (rh : RiemannHypothesis) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∃ σ, synthesize p = some σ ∧
      σ.length ≤ 4 * ell p ∧ accepts p σ = true := by
  obtain ⟨b,hb,ha⟩ := proposition2 rh
  have h7 := proposition7_of_inputs hc character_estimates scale_transport
  have hm : AdviceModels b := by
    filter_upwards [semantic_recovery h7 hb ha] with p hp
    intro inst
    obtain ⟨σ,hs,J,c,hg,hu,hc,_⟩ := hp
    exact ⟨σ,hs,J,c,hg,hu,hc⟩
  filter_upwards [accepts_of_models hm] with p hp
  intro hprime
  obtain ⟨σ,hs,hv⟩ := hp hprime
  change ∃ σ, (candidates (4 * ell p)).find? (accepts p) = some σ ∧ _
  cases e : (candidates (4 * ell p)).find? (accepts p) with
  | none => exact ((List.find?_eq_none.mp e) σ ((mem_candidates ..).mpr hs.le) hv).elim
  | some w =>
    exact ⟨w,rfl,(mem_candidates ..).mp (List.mem_of_find?_eq_some e),List.find?_some e⟩

#print axioms synthesis_of_corollary4
end

#print axioms accepts_of_models
#print axioms uniform_of_accepted
end CDHDLog.Machine.Test
