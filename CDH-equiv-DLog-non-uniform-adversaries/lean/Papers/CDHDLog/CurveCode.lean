import EulerCode
import Projection

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5.2. The machine evaluates f(ra) by Horner's rule on group labels.
It charges five CDH queries and uses ordinary group multiplication for
the four coefficient additions.
-/
noncomputable section
namespace CDHDLog.Machine
open scoped Classical

def hornerCode (i j : ℕ) : Program :=
  [.restore (i+1),.query (i+2),.copy (i+3),.copy (i+4),.copy (i+5),.copy (i+6),
   .query (i+7),.restore (i+8),.multiply (i+9),
   .query (i+10),.restore (i+11),.multiply (i+12),
   .query (i+13),.restore (i+14),.multiply (i+15),
   .query (i+16),.restore (i+17),.multiply j]

/- The hidden x and public handles r,a₃,a₂,a₁,a₀ are consumed.
The result is the handle of f(rx) at the head of the main stack. -/
variable {p : ℕ} [Fact p.Prime] (P : Presentation p)
  (a : Fin 4 → ZMod p) (x r : ZMod p) (bits : Tape → List Bool)
  (xs ys : List P.G) {code : Program} {i j : ℕ}
local instance : Group P.G := P.group

def coeffs (a : Fin 4 → ZMod p) (r : ZMod p) (ys : List P.G) :=
  P.label r :: P.label (a 3) :: P.label (a 2) :: P.label (a 1) :: P.label (a 0) :: ys

private theorem horner_step {s t u v : ZMod p} {i j : ℕ} {rest : Program}
    (h : At code i (.query (i+1) :: .restore (i+2) :: .multiply j :: rest)) (q : ℕ)
    (hz : u+t*s = v) :
    run P .forward code
      {pc := i, bits := bits, main := P.label t :: P.label s :: xs,
       aux := P.label u :: ys, queries := q} 3 =
      some {pc := j, bits := bits, main := P.label v :: xs, aux := ys, queries := q+1} := by
  simp only [run,Function.iterate_succ_apply,Function.iterate_zero_apply,step,
    Bind.bind,Option.bind,pure,h.head,h.tail.head,h.tail.tail.head,
    Equiv.symm_apply_apply,Implicit.add,hz]

theorem horner_run (h : At code i (hornerCode i j)) (q : ℕ) :
    run P .forward code
      {pc := i, bits := bits, main := P.label x :: xs, aux := coeffs P a r ys,
       queries := q} 18 =
      some {pc := j, bits := bits, main := P.label ((quintic a).eval (r*x)) :: xs,
            aux := ys, queries := q+5} := by
  unfold hornerCode at h
  let z := r*x
  have he : run P .forward code
      {pc := i, bits := bits, main := P.label x :: xs, aux := coeffs P a r ys,
       queries := q} 6 =
      some {pc := i+6, bits := bits,
            main := P.label z :: P.label z :: P.label z :: P.label z :: P.label z :: xs,
            aux := P.label (a 3) :: P.label (a 2) :: P.label (a 1) :: P.label (a 0) :: ys,
            queries := q+1} := by
    simp only [run,Function.iterate_succ_apply,Function.iterate_zero_apply,step,
      Bind.bind,Option.bind,pure,h.head,h.tail.head,h.tail.tail.head,
      h.tail.tail.tail.head,h.tail.tail.tail.tail.head,h.tail.tail.tail.tail.tail.head,
      coeffs,z,Equiv.symm_apply_apply]
  have h₃ := h.tail.tail.tail.tail.tail.tail
  have h₂ := h₃.tail.tail.tail
  have h₁ := h₂.tail.tail.tail
  have h₀ := h₁.tail.tail.tail
  have h3 := horner_step P bits (P.label z :: P.label z :: P.label z :: xs)
    (P.label (a 2) :: P.label (a 1) :: P.label (a 0) :: ys) h₃ (q+1)
    (show a 3 + z*z = a 3 + z*z from rfl)
  have h2 := horner_step P bits (P.label z :: P.label z :: xs)
    (P.label (a 1) :: P.label (a 0) :: ys) h₂ (q+2)
    (show a 2 + (a 3 + z*z)*z = _ from rfl)
  have h1 := horner_step P bits (P.label z :: xs) (P.label (a 0) :: ys) h₁ (q+3)
    (show a 1 + (a 2 + (a 3 + z*z)*z)*z = _ from rfl)
  have h0 := horner_step P bits xs ys h₀ (q+4)
    (show a 0 + (a 1 + (a 2 + (a 3 + z*z)*z)*z)*z = (quintic a).eval (r*x) by
      simp [quintic,z]; ring)
  exact seq_run P (seq_run P (seq_run P (seq_run P he h3) h2) h1) h0

def trialCode (b : Tape) (i yes no : ℕ) : Program :=
  hornerCode i (i+18) ++ (.save (i+19) :: eulerCode b (i+19) yes no)

/-- One real machine trial, with the public coefficient handles, multiplier
and exponent bits preloaded. This theorem accounts for the complete
evaluation and decision but leaves the public loading to the caller. -/
theorem trial_run {β : ℝ} (J : Jacobian (quintic a)) (hg : goodCurve β _ J)
    (b : Tape) {yes no : ℕ} (h : At code i (trialCode b i yes no)) (q : ℕ) :
    let v := (quintic a).eval (r*x)
    ∃ t ≤ 7*ell p+27, ∃ d ≤ 2*ell p+5,
      run P .forward code
        {pc := i, bits := Function.update bits b (p/2).bits.reverse,
         main := P.label x :: P.g :: xs, aux := coeffs P a r (P.g::ys), queries := q} t =
      some {pc := if IsSquare v then yes else no, bits := Function.update bits b [],
            main := P.g :: P.label (v^(p/2)) :: xs, aux := ys, queries := q+d} := by
  unfold trialCode at h
  let v := (quintic a).eval (r*x)
  let bits' := Function.update bits b (p/2).bits.reverse
  have he := horner_run P a x r bits' (P.g::xs) (P.g::ys) h.left q
  have h' := h.right
  change At code (i+18) _ at h'
  have hs : run P .forward code
      {pc := i+18, bits := bits', main := P.label v :: P.g :: xs, aux := P.g::ys,
       queries := q+5} 1 =
      some {pc := i+19, bits := bits', main := P.g::xs, aux := P.label v :: P.g :: ys,
            queries := q+5} := by
    simp only [run,Function.iterate_succ_apply,Function.iterate_zero_apply,step,
      Bind.bind,Option.bind,pure,h'.head]
  obtain ⟨t,ht,d,hd,hr⟩ := euler_run P v b bits xs ys h'.tail (hg.2.1 _) (q+5)
  refine ⟨18+1+t,by omega,5+d,by omega,?_⟩
  rw [← add_assoc q]
  exact seq_run P (seq_run P he hs) hr

/-- Charging every possible trial, even after the first success. -/
theorem trial_budget (c : Fin (ell p) → ZMod p) :
    (multipliers (quintic a) c).length * (2*ell p+5) ≤ 7000*ell p^4 := by
  have hl := Nat.clog_pos (by decide : 1 < 2) (Fact.out : p.Prime).one_lt
  rw [multiplier_count]
  calc
    _ ≤ 1000*ell p^3 * (7*ell p) :=
      Nat.mul_le_mul_left _ (by unfold ell; omega)
    _ = _ := by ring

#print axioms trial_run
#print axioms trial_budget
end CDHDLog.Machine
