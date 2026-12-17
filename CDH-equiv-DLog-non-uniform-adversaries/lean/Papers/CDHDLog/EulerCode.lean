import PowerCode

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5.1. Machine-level square test for the nonzero values used in the
multiplier search. The good-curve condition excludes all zeros.
-/
noncomputable section
namespace CDHDLog.Machine
open scoped Classical

/-- Input on main is the public generator. The auxiliary stack begins
with the hidden base and a spare generator. The exponent bits p/2 are
preloaded on stack b. The output jumps to yes or no and leaves the
generator and power on main, consuming the two auxiliary operands. -/
def eulerCode (b : Tape) (i yes no : ℕ) : Program :=
  powerCode b i (i+10) ++ [.copy (i+11),.invert (i+12),.multiply (i+13),
    .multiply (i+14),.restore (i+15),.equal yes no]

variable {p : ℕ} [Fact p.Prime] (P : Presentation p)
  (x : ZMod p) (b : Tape) (bits : Tape → List Bool) (xs ys : List P.G)
  {code : Program} {i yes no : ℕ}

local instance : Group P.G := P.group

theorem euler_run (h : At code i (eulerCode b i yes no)) (hx : x ≠ 0) (q : ℕ) :
    ∃ t ≤ 7*ell p+8, ∃ d ≤ 2*ell p,
      run P .forward code
        {pc := i, bits := Function.update bits b (p/2).bits.reverse, main := P.g :: xs,
         aux := P.label x :: P.g :: ys, queries := q} t =
      some {pc := if IsSquare x then yes else no, bits := Function.update bits b [],
            main := P.g :: P.label (x^(p/2)) :: xs, aux := ys, queries := q+d} := by
  unfold eulerCode at h
  obtain ⟨t,ht,d,hd,he⟩ := power_run P x b bits xs (P.g::ys) h.left (p/2) q
  have hp := (Fact.out : p.Prime).pos
  have hb : (p/2).bits.length ≤ ell p := by
    rw [Nat.size_eq_bits_len,Nat.size_le]
    exact (show p/2 < p by omega).trans_le (Nat.le_pow_clog (by decide : 1 < 2) p)
  refine ⟨t+6, by omega,d,by omega,seq_run P he ?_⟩
  have eq : P.g = P.label (x^(p/2)) ↔ IsSquare x := by
    have hg : P.label 1 = P.g := by rw [P.power,ZMod.val_one,pow_one]
    rw [← hg,P.label.injective.eq_iff,eq_comm,← ZMod.euler_criterion p hx]
  have h' := h.right
  change At code (i+10) _ at h'
  simp only [run,Function.iterate_succ_apply,Function.iterate_zero_apply,step,
    Bind.bind,Option.bind,pure,h'.head,h'.tail.head,h'.tail.tail.head,
    h'.tail.tail.tail.head,h'.tail.tail.tail.tail.head,h'.tail.tail.tail.tail.tail.head,
    inv_mul_cancel,one_mul,eq]

theorem test_curve {f : Pol p} {β : ℝ} (J : Jacobian f) (hg : goodCurve β f J)
    (h : At code i (eulerCode b i yes no)) (a r : ZMod p) (q : ℕ) :
    let v := f.eval (r*a)
    ∃ t ≤ 7*ell p+8, ∃ d ≤ 2*ell p,
      run P .forward code
        {pc := i, bits := Function.update bits b (p/2).bits.reverse, main := P.g :: xs,
         aux := P.label v :: P.g :: ys, queries := q} t =
      some {pc := if IsSquare v then yes else no, bits := Function.update bits b [],
            main := P.g :: P.label (v^(p/2)) :: xs, aux := ys, queries := q+d} :=
  euler_run P _ b bits xs ys h (hg.2.1 _) q

#print axioms euler_run
#print axioms test_curve
end CDHDLog.Machine
