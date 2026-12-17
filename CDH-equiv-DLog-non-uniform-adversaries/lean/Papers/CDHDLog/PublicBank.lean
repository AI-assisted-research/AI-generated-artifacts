import PublicControl

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5. Simultaneous public register computations. Each decision tree can
read the same original input, including after earlier outputs have been
placed above it. The compiler tracks the changing input offsets.
-/
noncomputable section
namespace CDHDLog.Machine.Public.Explicit
open Bits Bits.Regs
variable {n m p : ℕ} [Fact p.Prime]

def offset (k : ℕ) : Decision n → Fragment
  | .leaf x => expr x k
  | .test x y a b => ((expr y k).seq (expr x (k+1))).seq (conditional (offset k a) (offset k b))

def charge (k : ℕ) : Decision n → ℕ
  | .leaf x => cost x k
  | .test x y a b => cost y k + cost x (k+1) + (48 + max (charge k a) (charge k b))

theorem offset_ok (hp : 2 < p) (e : Fin n → ZMod p) (d : Decision n)
    (tmp r : File) (h : Small p tmp) :
    Cubic p (offset tmp.length d) (file p (env e tmp) r)
      (word (d.eval e) :: file p (env e tmp) r) (charge tmp.length d) := by
  induction d with
  | leaf x => exact expression hp e x tmp r h
  | test x y a b ih jh =>
    have hy := expression hp e y tmp r h
    have hx := expression hp e x _ r (h.cons (word_bound (y.eval e)))
    rw [file_env_cons,List.length_cons] at hx
    simp only [offset,charge,Decision.eval]
    apply (hy.seq hx).seq
    apply conditional_cubic
    · intro he
      rwa [ite_eq_left he]
    · intro he
      rwa [ite_eq_right he]

def output (e : Fin n → ZMod p) (ds : List (Decision n)) :=
  ds.map fun d => word (d.eval e)

def compute : List (Decision n) → Fragment
  | [] => pass 0
  | d :: ds => (compute ds).seq (offset ds.length d)

def total : List (Decision n) → ℕ
  | [] => 2
  | d :: ds => total ds + charge ds.length d

theorem compute_ok (hp : 2 < p) (e : Fin n → ZMod p) (ds : List (Decision n)) (r : File) :
    Cubic p (compute ds) (file p (env e) r)
      (output e ds ++ file p (env e) r) (total ds) := by
  induction ds with
  | nil =>
    exact (pass_ok (atRest (file p (env e) r)) 0).mono
      (Nat.le_mul_of_pos_right _ (weight_pos p))
  | cons d ds ih =>
    have h : Small p (output e ds) := by
      intro w hw
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hw
      exact word_bound _
    have ht := offset_ok hp e d _ r h
    have he : file p (env e (output e ds)) r = output e ds ++ file p (env e) r := by
      simp only [file,env,List.nil_append,List.append_assoc]
    rw [he,show (output e ds).length = ds.length by simp [output]] at ht
    exact ih.seq ht

theorem vector_ok (hp : 2 < p) (e : Fin n → ZMod p) (D : Fin m → Decision n) (r : File) :
    Cubic p (compute (List.ofFn D)) (file p (env e) r)
      (env (Bank.eval D e) ++ file p (env e) r) (total (List.ofFn D)) := by
  have he := compute_ok hp e (List.ofFn D) r
  simpa only [output,List.map_ofFn,Function.comp_def,env,List.nil_append,Bank.eval] using he

#print axioms vector_ok
end CDHDLog.Machine.Public.Explicit
