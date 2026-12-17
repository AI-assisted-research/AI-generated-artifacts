import FieldCode

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5.1. Finite control over field operations, compiled into the given
machine. Branches may depend only on equality of computed labels.
Both paths retain the original input stack and continue at the same address.
-/
noncomputable section
namespace CDHDLog.Machine
open FieldExpr
variable {p n : ℕ} [Fact p.Prime] (P : Presentation p)
local instance : Group P.G := P.group

/-- Drop a single label by forming the identity and multiplying it into
the next slot. The next slot must exist. -/
def discard : Block := Block.copy.thenDo (Block.invert.thenDo
    (Block.multiply.thenDo Block.multiply))

omit [Fact p.Prime] in
theorem discard_ok (x y : P.G) (s t : List P.G) :
    Straight P discard (x::y::s) t (y::s) t 0 := by
  have h := (Block.copy_ok P x (y::s) t).seq ((Block.invert_ok P x (x::y::s) t).seq
    ((Block.multiply_ok P x⁻¹ x (y::s) t).seq (Block.multiply_ok P (x⁻¹*x) y s t)))
  rw [inv_mul_cancel,one_mul] at h
  exact h

def discardTwo : Block := discard.thenDo discard

omit [Fact p.Prime] in
theorem discard_two (x y z : P.G) (s t : List P.G) :
    Straight P discardTwo (x::y::z::s) t (z::s) t 0 :=
  (discard_ok P x y (z::s) t).seq (discard_ok P y z s t)

inductive Decision (n : ℕ) where
  | leaf (value : FieldExpr n)
  | test (x y : FieldExpr n) (yes no : Decision n)

namespace Decision
def eval (env : Fin n → ZMod p) : Decision n → ZMod p
  | .leaf x => x.eval env
  | .test x y a b => if x.eval env = y.eval env then a.eval env else b.eval env

def time : Decision n → ℕ → ℕ
  | .leaf x,l => x.time 0 l + 2
  | .test x y a b,l => x.time 0 l + y.time 1 l + 1 + 8 + max (a.time l) (b.time l)

def calls : Decision n → ℕ → ℕ
  | .leaf x,l => x.calls l
  | .test x y a b,l => x.calls l + y.calls l + max (a.calls l) (b.calls l)

/-- Branch arms have cleanup prefixes and explicit continuations. -/
def compile : Decision n → ℕ → Block
  | .leaf x, j => (x.compile 0).thenDo (fun i => [.save (i+1),.restore j])
  | .test x y a b, j =>
      ((x.compile 0).thenDo (y.compile 1)).thenDo fun i =>
        let yes := discardTwo.thenDo (a.compile j) (i+1)
        let noAddr := i+1+yes.length
        .equal (i+1) noAddr :: (yes ++ discardTwo.thenDo (b.compile j) noAddr)

variable (env : Fin n → ZMod p) (tail aux : List P.G)
  (bits : Tape → List Bool) (code : Program)

private def finish (v : ZMod p) (j : ℕ) (q : ℕ) : State P.G :=
  {pc := j, bits := tapes bits (p-2).bits.reverse [],
   main := P.label v :: envStack P env [] tail, aux := aux, queries := q}

/-- Formal semantics of a single compiled decision tree applied to a fixed
environment. The bounds charge the more costly of the two branches. -/
def Executes (D : Decision n) (j : ℕ) : Prop :=
  ∀ i, At code i (D.compile j i) → ∀ q,
    ∃ t ≤ D.time (ell p), ∃ d ≤ D.calls (ell p),
      run P .forward code
        {pc := i, bits := tapes bits (p-2).bits.reverse [],
         main := envStack P env [] tail, aux := aux, queries := q} t =
      some (finish P env tail aux bits (D.eval env) j (q+d))

private theorem arm {D : Decision n} {j : ℕ} (h : Executes P env tail aux bits code D j)
    (x y : P.G) (i : ℕ) (ha : At code i (discardTwo.thenDo (D.compile j) i)) (q : ℕ) :
    ∃ t ≤ D.time (ell p), ∃ d ≤ D.calls (ell p),
      run P .forward code
        {pc := i, bits := tapes bits (p-2).bits.reverse [],
         main := x :: y :: envStack P env [] tail, aux := aux, queries := q} (8+t) =
      some (finish P env tail aux bits (D.eval env) j (q+d)) := by
  have h₀ := discard_two P x y P.g (List.ofFn (fun k => P.label (env k)) ++ tail) aux
    code i ha.left (tapes bits (p-2).bits.reverse []) q
  obtain ⟨t,ht,d,hd,he⟩ := h _ ha.right q
  exact ⟨t,ht,d,hd,seq_run P h₀ he⟩

theorem correct (hp : 2 < p) (D : Decision n) (j : ℕ) :
    Executes P env tail aux bits code D j := by
  induction D with
  | leaf x =>
    intro i hi q
    obtain ⟨t,ht,d,hd,he⟩ :=
      FieldExpr.correct P hp env x [] tail aux code i hi.left bits q
    refine ⟨t+2,Nat.add_le_add_right ht _,d,hd,seq_run P he ?_⟩
    have hh := hi.right
    simp only [run,Function.iterate_succ_apply,Function.iterate_zero_apply,step,
      Bind.bind,Option.bind,pure,List.length_nil,hh.head,hh.tail.head,finish,eval]
  | test x y a b ih jh =>
    intro i hi q
    let pred := (x.compile 0).thenDo (y.compile 1)
    let k := i+(pred i).length
    let fall := k+1+(discardTwo.thenDo (a.compile j) (k+1)).length
    let bst := tapes bits (p-2).bits.reverse []
    let vx := P.label (x.eval env)
    let vy := P.label (y.eval env)
    have h₀ := (FieldExpr.correct P hp env x [] tail aux).seq
      (FieldExpr.correct P hp env y [vx] tail aux)
    obtain ⟨t,ht,d,hd,he⟩ := h₀ code i hi.left bits q
    have hh := hi.right
    have hc : code[k]? = some (.equal (k+1) fall) := hh.head
    have hen : run P .forward code
        {pc := k, bits := bst, main := vy::vx::envStack P env [] tail, aux := aux, queries := q+d} 1 =
        some {pc := if x.eval env = y.eval env then k+1 else fall, bits := bst,
              main := vy::vx::envStack P env [] tail, aux := aux, queries := q+d} := by
      simp only [run,Function.iterate_succ_apply,Function.iterate_zero_apply,step,
        Bind.bind,Option.bind,pure,hc,vx,vy,P.label.injective.eq_iff,eq_comm (a := y.eval env)]
    have hr := seq_run P he hen
    change t ≤ x.time 0 (ell p) + y.time 1 (ell p) at ht
    rw [time,calls,eval]
    by_cases hxy : x.eval env = y.eval env
    · obtain ⟨t',ht',d',hd',he'⟩ := arm P env tail aux bits code ih vy vx (k+1) hh.tail.left (q+d)
      rw [ite_eq_left hxy] at hr ⊢
      refine ⟨t+1+(8+t'),by omega,d+d',by omega,?_⟩
      rw [← add_assoc q]
      exact seq_run P hr he'
    · obtain ⟨t',ht',d',hd',he'⟩ := arm P env tail aux bits code jh vy vx fall hh.tail.right (q+d)
      rw [ite_eq_right hxy] at hr ⊢
      refine ⟨t+1+(8+t'),by omega,d+d',by omega,?_⟩
      rw [← add_assoc q]
      exact seq_run P hr he'

#print axioms correct
end Decision
end CDHDLog.Machine
