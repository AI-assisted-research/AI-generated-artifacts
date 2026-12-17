import CantorCompile

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5.1. From two reduced pairs on a normalized quintic, one machine
fragment per output coefficient. All bounds are uniform over primes,
presentations, inputs and admissible group laws.
-/
noncomputable section
namespace CDHDLog.Machine.CantorCode
open Polynomial
variable {p : ℕ} [Fact p.Prime]

def pack (a : Fin 4 → ZMod p) (x y : Reduced (quintic a)) : Fin 14 → ZMod p :=
  ![a 0,a 1,a 2,a 3,
    x.u.coeff 0,x.u.coeff 1,x.u.coeff 2,x.v.coeff 0,x.v.coeff 1,
    y.u.coeff 0,y.u.coeff 1,y.u.coeff 2,y.v.coeff 0,y.v.coeff 1]

private def model : PolyFamily 14 := fun s =>
  quintic ![s.val 0,s.val 1,s.val 2,s.val 3]

private def quad (i j k : Fin 14) : PolyFamily 14 := fun s =>
  C (s.val i) + C (s.val j)*X + C (s.val k)*X^2

private def lin (i j : Fin 14) : PolyFamily 14 := fun s =>
  C (s.val i) + C (s.val j)*X

private theorem model_code : PolyCode model := by
  have x := PolyCode.X_code (n := 14)
  have c := fun j : Fin 14 => PolyCode.const (ScalarCode.var j)
  exact ((((x.pow 5).add ((c 3).mul (x.pow 3))).add ((c 2).mul (x.pow 2))).add
    ((c 1).mul x)).add (c 0)

private theorem quad_code (i j k : Fin 14) : PolyCode (quad i j k) :=
  ((PolyCode.const (ScalarCode.var i)).add ((PolyCode.const (ScalarCode.var j)).mul
    PolyCode.X_code)).add ((PolyCode.const (ScalarCode.var k)).mul (PolyCode.X_code.pow 2))

private theorem lin_code (i j : Fin 14) : PolyCode (lin i j) :=
  (PolyCode.const (ScalarCode.var i)).add ((PolyCode.const (ScalarCode.var j)).mul PolyCode.X_code)

private theorem expandU {f : Pol p} (a : Reduced f) :
    C (a.u.coeff 0) + C (a.u.coeff 1)*X + C (a.u.coeff 2)*X^2 = a.u := by
  simpa [Finset.sum_range_succ] using
    (a.u.as_sum_range_C_mul_X_pow' (n := 3) (Nat.lt_succ_of_le a.small)).symm

private theorem expandV {f : Pol p} (a : Reduced f) :
    C (a.v.coeff 0) + C (a.v.coeff 1)*X = a.v := by
  have hv : a.v.natDegree < 2 := by
    by_cases h : a.v = 0
    · simp [h]
    have he := a.lower
    rw [degree_eq_natDegree h,degree_eq_natDegree a.monic.ne_zero] at he
    exact (WithBot.coe_lt_coe.mp he).trans_le a.small
  simpa [Finset.sum_range_succ] using
    (a.v.as_sum_range_C_mul_X_pow' (n := 2) hv).symm

/-- Index 0,1,2 select the coefficients of U. Indices 3 and 4 select V. -/
def wire {f : Pol p} (r : Reduced f) (i : Fin 5) :=
  if i.val < 3 then r.u.coeff i.val else r.v.coeff (i.val-3)

theorem wire_program (i : Fin 5) :
    ∃ d : Decision 14, ∀ (p : ℕ) [Fact p.Prime] (a : Fin 4 → ZMod p)
      (J : Jacobian (quintic a)) (x y : Reduced (quintic a)),
      let := J.law
      d.eval (pack a x y) = wire (x+y) i := by
  obtain ⟨hu,hv⟩ := compiled model_code (quad_code 4 5 6) (lin_code 7 8)
    (quad_code 9 10 11) (lin_code 12 13)
  let program := if i.val < 3 then (hu.coeff i.val).choose else (hv.coeff (i.val-3)).choose
  refine ⟨program,?_⟩
  intro p inst a J x y
  let := J.law
  let s : Input 14 := {p := p,val := pack a x y}
  have hm : model s = quintic a := by
    have h : ![a 0,a 1,a 2,a 3] = a := by funext j; fin_cases j <;> rfl
    exact congrArg quintic h
  have h₁ : quad 4 5 6 s = x.u := expandU x
  have h₂ : quad 9 10 11 s = y.u := expandU y
  have h₃ : lin 7 8 s = x.v := expandV x
  have h₄ : lin 12 13 s = y.v := expandV y
  have hd : (quintic a).natDegree = 5 := by
    unfold quintic
    compute_degree!
  obtain ⟨he,hf⟩ := addition hd J x y
  dsimp only [program,wire]
  split
  · have h := (hu.coeff i.val).choose_spec s
    dsimp only at h
    rw [hm,h₁,h₂,h₃,h₄] at h
    rw [he]
    exact h
  · have h := (hv.coeff (i.val-3)).choose_spec s
    dsimp only at h
    rw [hm,h₁,h₂,h₃,h₄] at h
    rw [hf]
    exact h

/-- Fixed public instructions implement one complete output wire of Cantor
addition. Both transition and oracle costs are linear in the order length.
The result is a label, and the 14 labeled inputs remain in place. -/
theorem wire_machine (i : Fin 5) :
    ∃ (block : ℕ → Block) (C : ℕ), ∀ (p : ℕ) [Fact p.Prime], 2 < p →
      ∀ (a : Fin 4 → ZMod p) (J : Jacobian (quintic a)) (x y : Reduced (quintic a)),
      let := J.law
      ∀ (P : Presentation p) (code : Program) (start stop : ℕ), At code start (block stop start) →
      ∀ (bits : Tape → List Bool) (tail aux : List P.G) (q : ℕ),
      let bst := tapes bits (p-2).bits.reverse []
      let st := FieldExpr.envStack P (pack a x y) [] tail
      ∃ t ≤ C*ell p, ∃ d ≤ C*ell p,
        run P .forward code {pc := start,bits := bst,main := st,aux := aux,queries := q} t =
        some {pc := stop,bits := bst,main := P.label (wire (x+y) i)::st,aux := aux,queries := q+d} := by
  obtain ⟨prog,hprog⟩ := wire_program i
  refine ⟨prog.compile,max (prog.time 1) (prog.calls 1),?_⟩
  intro p inst hp a J x y
  let := J.law
  dsimp only
  intro P code start stop h bits tail aux q
  obtain ⟨t,ht,d,hd,he⟩ :=
    Decision.correct P (pack a x y) tail aux bits code hp prog stop start h q
  obtain ⟨ht',hd'⟩ := prog.linear (ell p) (Nat.clog_pos (by decide) inst.out.one_lt)
  refine ⟨t,ht.trans (ht'.trans (Nat.mul_le_mul_right _ (le_max_left _ _))),d,
    hd.trans (hd'.trans (Nat.mul_le_mul_right _ (le_max_right _ _))),?_⟩
  rw [← hprog p a J x y]
  exact he

#print axioms wire_machine
end CDHDLog.Machine.CantorCode
