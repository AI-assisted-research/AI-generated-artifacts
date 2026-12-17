import MachineCode

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5.1. Compositional compiler for static group-stack instructions.
Blocks are finite lists with addresses parameterized by their entry point.
The machine itself has no extra instructions.
-/
noncomputable section
namespace CDHDLog.Machine

abbrev Block := ℕ → Program

/-- Concatenation, with the second block assembled at its true position. -/
def Block.thenDo (a b : Block) : Block :=
  fun i => a i ++ b (i+(a i).length)

/-- Running the block executes one instruction per position, preserves
all four bit tapes, and adds exactly q to the oracle counter. -/
def Straight {p : ℕ} (P : Presentation p) (a : Block) (s t u v : List P.G) (q : ℕ) :=
  ∀ (code : Program) (i : ℕ), At code i (a i) → ∀ bits : Tape → List Bool, ∀ n : ℕ,
    run P .forward code {pc := i,bits := bits,main := s,aux := t,queries := n} (a i).length =
      some {pc := i+(a i).length,bits := bits,main := u,aux := v,queries := n+q}

variable {p : ℕ} {P : Presentation p}
local instance : Group P.G := P.group

theorem Straight.seq {a b : Block} {s t u v y z : List P.G} {q r : ℕ}
    (h : Straight P a s t u v q) (k : Straight P b u v y z r) :
    Straight P (a.thenDo b) s t y z (q+r) := by
  intro code i ha bits n
  unfold Block.thenDo at ha ⊢
  rw [List.length_append,← add_assoc,← add_assoc n]
  exact seq_run P (h code i ha.left bits n) (k code _ ha.right bits _)

namespace Block

def copy : Block := fun i => [.copy (i+1)]
def save : Block := fun i => [.save (i+1)]
def restore : Block := fun i => [.restore (i+1)]
def invert : Block := fun i => [.invert (i+1)]
def multiply : Block := fun i => [.multiply (i+1)]
def query : Block := fun i => [.query (i+1)]

variable (P : Presentation p) (x y : P.G) (s t : List P.G)

theorem copy_ok : Straight P copy (x::s) t (x::x::s) t 0 := by
  intro code i h bits n
  simp only [copy,List.length_cons,List.length_nil,run,Function.iterate_succ_apply,
    Function.iterate_zero_apply,step,Bind.bind,Option.bind,pure,h.head,Nat.add_zero]

theorem save_ok : Straight P save (x::s) t s (x::t) 0 := by
  intro code i h bits n
  simp only [save,List.length_cons,List.length_nil,run,Function.iterate_succ_apply,
    Function.iterate_zero_apply,step,Bind.bind,Option.bind,pure,h.head,Nat.add_zero]

theorem restore_ok : Straight P restore s (x::t) (x::s) t 0 := by
  intro code i h bits n
  simp only [restore,List.length_cons,List.length_nil,run,Function.iterate_succ_apply,
    Function.iterate_zero_apply,step,Bind.bind,Option.bind,pure,h.head,Nat.add_zero]

theorem invert_ok : Straight P invert (x::s) t (x⁻¹::s) t 0 := by
  intro code i h bits n
  simp only [invert,List.length_cons,List.length_nil,run,Function.iterate_succ_apply,
    Function.iterate_zero_apply,step,Bind.bind,Option.bind,pure,h.head,Nat.add_zero]

theorem multiply_ok : Straight P multiply (x::y::s) t (x*y::s) t 0 := by
  intro code i h bits n
  simp only [multiply,List.length_cons,List.length_nil,run,Function.iterate_succ_apply,
    Function.iterate_zero_apply,step,Bind.bind,Option.bind,pure,h.head,Nat.add_zero]

theorem query_ok : Straight P query (x::y::s) t
    (P.label (P.label.symm x * P.label.symm y)::s) t 1 := by
  intro code i h bits n
  simp only [query,List.length_cons,List.length_nil,run,Function.iterate_succ_apply,
    Function.iterate_zero_apply,step,Bind.bind,Option.bind,pure,h.head]

/-- (x,y) ↦ (xy,y). The second factor is retained. -/
def upper : Block := save.thenDo (copy.thenDo (restore.thenDo multiply))

theorem upper_ok : Straight P upper (x::y::s) t (x*y::y::s) t 0 :=
  (save_ok P x (y::s) t).seq ((copy_ok P y s (x::t)).seq
    ((restore_ok P x (y::y::s) t).seq (multiply_ok P x y (y::s) t)))

/-- (x,y) ↦ (x,xy). The first factor is retained. -/
def lower : Block := copy.thenDo (save.thenDo (multiply.thenDo restore))

theorem lower_ok : Straight P lower (x::y::s) t (x::x*y::s) t 0 :=
  (copy_ok P x (y::s) t).seq ((save_ok P x (x::y::s) t).seq
    ((multiply_ok P x y s (x::t)).seq (restore_ok P x (x*y::s) t)))

/-- The opaque stacks lack a swap instruction. This 17-instruction
implementation works even before using commutativity of powers of g. -/
def swap : Block :=
  upper.thenDo (save.thenDo (invert.thenDo (restore.thenDo (lower.thenDo
    (invert.thenDo (upper.thenDo invert))))))

theorem swap_ok : Straight P swap (x::y::s) t (y::x::s) t 0 := by
  have h := (upper_ok P x y s t).seq ((save_ok P (x*y) (y::s) t).seq
    ((invert_ok P y s (x*y::t)).seq ((restore_ok P (x*y) (y⁻¹::s) t).seq
    ((lower_ok P (x*y) y⁻¹ s t).seq ((invert_ok P (x*y) (x*y*y⁻¹::s) t).seq
    ((upper_ok P (x*y)⁻¹ (x*y*y⁻¹) s t).seq
      (invert_ok P ((x*y)⁻¹*(x*y*y⁻¹)) (x*y*y⁻¹::s) t)))))))
  simp only [mul_inv_cancel_right,mul_inv_rev,inv_mul_cancel_right,inv_inv] at h
  exact h

/-- Copy the value at zero-based depth n, retaining the entire prior stack. -/
def duplicate : ℕ → Block
  | 0 => copy
  | n+1 => save.thenDo ((duplicate n).thenDo (restore.thenDo swap))

theorem duplicate_ok (n : ℕ) (h : s[n]? = some x) :
    Straight P (duplicate n) s t (x::s) t 0 := by
  induction n generalizing s t with
  | zero =>
    cases s with
    | nil => simp at h
    | cons y s =>
      simp at h
      subst y
      exact copy_ok P x s t
  | succ n ih =>
    cases s with
    | nil => simp at h
    | cons y s =>
      exact (save_ok P y s t).seq ((ih s (y::t) h).seq
        ((restore_ok P y (x::s) t).seq (swap_ok P y x s t)))

theorem duplicate_length (n i : ℕ) : (duplicate n i).length = 1+19*n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [duplicate]
    simp only [thenDo,List.length_append,ih]
    simp [save,restore,swap,upper,lower,thenDo,copy,invert,multiply]
    omega

end Block
#print axioms Block.duplicate_ok
end CDHDLog.Machine
