import ReusablePower

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5.1. A fixed compiler for field expressions including division. The two
reserved tapes are restored after each operation, allowing repeated
inversion in a larger program. The input labels are retained.
-/
noncomputable section
namespace CDHDLog.Machine
variable {p : ℕ} (P : Presentation p)

/-- A compositional contract for looping blocks, with separate bounds on
transitions and CDH calls. The nonreserved bit stacks are framed through. -/
def Bounded (a : Block) (s t u v : List P.G) (time cost : ℕ) :=
  ∀ (code : Program) (i : ℕ), At code i (a i) → ∀ bits : Tape → List Bool, ∀ n : ℕ,
    let bst := tapes bits (p-2).bits.reverse []
    ∃ k ≤ time, ∃ d ≤ cost,
      run P .forward code {pc := i,bits := bst,main := s,aux := t,queries := n} k =
        some {pc := i+(a i).length,bits := bst,main := u,aux := v,queries := n+d}

variable {P} {a b : Block} {s t u v y z : List P.G} {q r j k : ℕ}

theorem Straight.bounded (h : Straight P a s t u v q) (hl : ∀ i, (a i).length = k) :
    Bounded P a s t u v k q := by
  intro code i ha bits n bs
  exact ⟨_,(hl i).le,_,le_rfl,h code i ha bs n⟩

theorem Bounded.seq (h : Bounded P a s t u v k q) (l : Bounded P b u v y z j r) :
    Bounded P (a.thenDo b) s t y z (k+j) (q+r) := by
  intro code i ha bits n bs
  unfold Block.thenDo at ha
  obtain ⟨m,hm,d,hd,he⟩ := h code i ha.left bits n
  obtain ⟨m',hm',d',hd',he'⟩ := l code _ ha.right bits (n+d)
  refine ⟨m+m',Nat.add_le_add hm hm',d+d',Nat.add_le_add hd hd',?_⟩
  rw [Block.thenDo,List.length_append,← add_assoc,← add_assoc n]
  exact seq_run P he he'

variable [Fact p.Prime] (P)

theorem reciprocal (hp : 2 < p) (x : ZMod p) (s t : List P.G) :
    Bounded P reusablePower (P.g::s) (P.label x::t) (P.label x⁻¹::s) t
      (10*ell p+7) (2*ell p) := by
  intro code i ha bits n bs
  obtain ⟨j,hj,d,hd,he⟩ := reusable_run P x bits s t ha (p-2) n
  have hn : (p-2).bits.length ≤ ell p := by
    rw [Nat.size_eq_bits_len,Nat.size_le]
    exact (show p-2 < p by omega).trans_le (Nat.le_pow_clog (by decide : 1 < 2) p)
  have he' : P.label (x^(p-2)) = P.label x⁻¹ := by
    by_cases h : x = 0
    · simp [h,show p-2 ≠ 0 by omega]
    exact (Implicit.power_correct P x (p-2)).1.symm.trans (Implicit.inversion P x h).1
  rw [he'] at he
  exact ⟨j,by omega,d,by omega,he⟩

/-- The arithmetic language has a fixed number of input slots. Inverse
at zero is defined to be zero, matching the field convention in Lean. -/
inductive FieldExpr (n : ℕ) where
  | one
  | var (i : Fin n)
  | neg (x : FieldExpr n)
  | add (x y : FieldExpr n)
  | mul (x y : FieldExpr n)
  | inv (x : FieldExpr n)

namespace FieldExpr
variable {n : ℕ}

def eval (env : Fin n → ZMod p) : FieldExpr n → ZMod p
  | .one => 1
  | .var i => env i
  | .neg x => -x.eval env
  | .add x y => x.eval env + y.eval env
  | .mul x y => x.eval env * y.eval env
  | .inv x => (x.eval env)⁻¹

def divide (x y : FieldExpr n) := mul x (inv y)

/-- k temporary labels precede the generator and the inputs on main. -/
def compile : FieldExpr n → ℕ → Block
  | .one, k => Block.duplicate k
  | .var i, k => Block.duplicate (k+1+i.val)
  | .neg x, k => (x.compile k).thenDo Block.invert
  | .add x y, k => ((x.compile k).thenDo (y.compile (k+1))).thenDo Block.multiply
  | .mul x y, k => ((x.compile k).thenDo (y.compile (k+1))).thenDo Block.query
  | .inv x, k => (((x.compile k).thenDo Block.save).thenDo (Block.duplicate k)).thenDo reusablePower

def time : FieldExpr n → ℕ → ℕ → ℕ
  | .one, k, _ => 1+19*k
  | .var i, k, _ => 1+19*(k+1+i.val)
  | .neg x, k, l => x.time k l+1
  | .add x y, k, l | .mul x y, k, l => x.time k l + y.time (k+1) l + 1
  | .inv x, k, l => x.time k l + 1 + (1+19*k) + (10*l+7)

def calls : FieldExpr n → ℕ → ℕ
  | .one, _ | .var _, _ => 0
  | .neg x, l => x.calls l
  | .add x y, l => x.calls l + y.calls l
  | .mul x y, l => x.calls l + y.calls l + 1
  | .inv x, l => x.calls l + 2*l

def envStack (env : Fin n → ZMod p) (tmp tail : List P.G) :=
  tmp ++ (P.g :: (List.ofFn (fun i => P.label (env i)) ++ tail))

omit [Fact p.Prime] in
private theorem generator (env : Fin n → ZMod p) (tmp tail aux : List P.G) :
    Bounded P (Block.duplicate tmp.length) (envStack P env tmp tail) aux
      (P.g :: envStack P env tmp tail) aux (1+19*tmp.length) 0 :=
  (Block.duplicate_ok P P.g _ aux _ (by simp [envStack])).bounded
    (Block.duplicate_length _)

/-- Uniform compilation theorem for all prime fields of odd order. -/
theorem correct (hp : 2 < p) (env : Fin n → ZMod p) (x : FieldExpr n) (tmp tail aux : List P.G) :
    Bounded P (x.compile tmp.length) (envStack P env tmp tail) aux
      (P.label (x.eval env) :: envStack P env tmp tail) aux
      (x.time tmp.length (ell p)) (x.calls (ell p)) := by
  induction x generalizing tmp with
  | one =>
    have he : P.label 1 = P.g := by
      let := P.group
      rw [P.power,ZMod.val_one,pow_one]
    rw [eval,he]
    exact generator P env tmp tail aux
  | var j =>
    apply Straight.bounded _ (Block.duplicate_length _)
    apply Block.duplicate_ok
    rw [envStack,List.getElem?_append_right (by omega)]
    rw [show tmp.length+1+j.val-tmp.length = j.val+1 by omega,List.getElem?_cons_succ,
      List.getElem?_append_left (by simp)]
    simp [eval]
  | neg x ih =>
    have h := (ih tmp).seq ((Block.invert_ok P _ _ _).bounded (k := 1) (fun _ => rfl))
    rw [Implicit.neg] at h
    exact h
  | add x y ih jh =>
    have h := ((ih tmp).seq (jh (P.label (x.eval env)::tmp))).seq
      ((Block.multiply_ok P (P.label (y.eval env)) (P.label (x.eval env)) (envStack P env tmp tail)
        aux).bounded (k := 1) (fun _ => rfl))
    rw [Implicit.add,add_comm (y.eval env)] at h
    exact h
  | mul x y ih jh =>
    have h := ((ih tmp).seq (jh (P.label (x.eval env)::tmp))).seq
      ((Block.query_ok P (P.label (y.eval env)) (P.label (x.eval env)) (envStack P env tmp tail)
        aux).bounded (k := 1) (fun _ => rfl))
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,mul_comm (y.eval env)] at h
    exact h
  | inv x ih =>
    exact (((ih tmp).seq ((Block.save_ok P _ _ _).bounded (k := 1) (fun _ => rfl))).seq
      (generator P env tmp tail (P.label (x.eval env) :: aux))).seq
      (reciprocal P hp _ _ _)

theorem division (hp : 2 < p) (env : Fin n → ZMod p) (x y : FieldExpr n) (tmp tail aux : List P.G) :
    Bounded P ((x.divide y).compile tmp.length) (envStack P env tmp tail) aux
      (P.label (x.eval env / y.eval env) :: envStack P env tmp tail) aux
      ((x.divide y).time tmp.length (ell p)) ((x.divide y).calls (ell p)) := by
  rw [div_eq_mul_inv]
  exact correct P hp env (x.divide y) tmp tail aux

#print axioms correct
#print axioms division
end FieldExpr
end CDHDLog.Machine
