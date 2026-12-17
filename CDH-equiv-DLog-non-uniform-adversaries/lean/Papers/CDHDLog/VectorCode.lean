import CantorMachine
import Roots

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5. Compiling simultaneous assignments to a finite bank of hidden registers.
The new bank is pushed above the old bank. Its size, and thus the cost of
addressing any register, is independent of every preceding iteration.
-/

noncomputable section
namespace CDHDLog.Machine
open FieldExpr
variable {n m p : ℕ} [Fact p.Prime] (P : Presentation p)

namespace Decision

theorem length_eq (d : Decision n) (i j k : ℕ) :
    (d.compile j i).length = (d.compile k i).length := by
  induction d generalizing i with
  | leaf x => simp only [compile,Block.thenDo,List.length_append,List.length_cons,List.length_nil]
  | test x y a b ih jh =>
    simp only [compile,Block.thenDo,List.length_append,List.length_cons,ih,jh]

def fallthrough (d : Decision n) : Block :=
  fun i => d.compile (i + (d.compile 0 i).length) i

def bound (d : Decision n) := max (d.time 1) (d.calls 1)

theorem bounded (hp : 2 < p) (e : Fin n → ZMod p) (tail aux : List P.G) (d : Decision n) :
    Bounded P d.fallthrough (envStack P e [] tail) aux
      (P.label (d.eval e) :: envStack P e [] tail) aux (d.bound*ell p) (d.bound*ell p) := by
  intro code i ha bits q bs
  obtain ⟨t,ht,c,hc,hr⟩ := d.correct P e tail aux bits code hp _ i ha q
  obtain ⟨ht',hc'⟩ := d.linear (ell p) (Nat.clog_pos (by decide) (Fact.out : p.Prime).one_lt)
  refine ⟨t,ht.trans (ht'.trans (Nat.mul_le_mul_right _ (le_max_left _ _))),c,
    hc.trans (hc'.trans (Nat.mul_le_mul_right _ (le_max_right _ _))),?_⟩
  rw [fallthrough,length_eq d i _ 0]
  exact hr
end Decision

namespace Bank
def compile : List (Decision n) → Block
  | [] => fun _ => []
  | d :: ds => d.fallthrough.thenDo (Block.save.thenDo ((compile ds).thenDo Block.restore))

def bound : List (Decision n) → ℕ
  | [] => 0
  | d :: ds => d.bound + 1 + bound ds + 1

variable {P}

omit [Fact p.Prime] in
theorem weaken {a : Block} {s t u v : List P.G} {i j k l : ℕ}
    (h : Bounded P a s t u v i j) (hi : i ≤ k) (hj : j ≤ l) : Bounded P a s t u v k l := by
  intro code x h₀ bits q bs
  obtain ⟨t,ht,c,hc,hr⟩ := h code x h₀ bits q
  exact ⟨t,ht.trans hi,c,hc.trans hj,hr⟩

variable (P)

theorem correct (hp : 2 < p) (e : Fin n → ZMod p) (tail aux : List P.G) (ds : List (Decision n)) :
    Bounded P (compile ds) (envStack P e [] tail) aux
      (ds.map (fun d => P.label (d.eval e)) ++ envStack P e [] tail) aux
      (bound ds * ell p) (bound ds * ell p) := by
  induction ds generalizing aux with
  | nil =>
    intro code i _ bits q _
    exact ⟨0,Nat.zero_le _,0,Nat.zero_le _,rfl⟩
  | cons d ds ih =>
    let g := P.label (d.eval e)
    have h := (d.bounded P hp e tail aux).seq
      (((Block.save_ok P g (envStack P e [] tail) aux).bounded (k := 1) (fun _ => rfl)).seq
        ((ih (g::aux)).seq ((Block.restore_ok P g _ aux).bounded (k := 1) (fun _ => rfl))))
    have := Nat.clog_pos (by decide : 1 < 2) (Fact.out : p.Prime).one_lt
    change 0 < ell p at this
    apply weaken h <;> simp only [bound,add_mul,one_mul] <;> omega

def emit (D : Fin m → Decision n) := Decision.leaf FieldExpr.one :: List.ofFn D

def transfer (D : Fin m → Decision n) := compile (emit D)

def eval (D : Fin m → Decision n) (e : Fin n → ZMod p) (i : Fin m) :=
  (D i).eval e

theorem transfer_correct (hp : 2 < p) (e : Fin n → ZMod p) (tail aux : List P.G)
    (D : Fin m → Decision n) :
    Bounded P (transfer D) (envStack P e [] tail) aux
      (envStack P (eval D e) [] (envStack P e [] tail)) aux
      (bound (emit D)*ell p) (bound (emit D)*ell p) := by
  have h := correct P hp e tail aux (emit D)
  simpa only [emit,transfer,List.map_cons,List.map_ofFn,List.cons_append,
    Decision.eval,FieldExpr.eval,Implicit.one_label,envStack,List.nil_append,eval,
    Function.comp_def] using h

end Bank
#print axioms Bank.transfer_correct
end CDHDLog.Machine
