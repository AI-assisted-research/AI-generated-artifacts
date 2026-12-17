import PublicUnary

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5. Compile the same field expressions as in FieldCode, this time over
ordinary binary words. Execution takes cubic time without CDH queries.
-/
noncomputable section
namespace CDHDLog.Machine.Public.Explicit
open Bits Bits.Regs
variable {n p : ℕ} [Fact p.Prime]

def env (e : Fin n → ZMod p) (tmp : File := []) := tmp ++ List.ofFn (fun j => word (e j))

theorem env_small (e : Fin n → ZMod p) {tmp : File} (h : Small p tmp) :
    Small p (env e tmp) := by
  intro w hw
  rcases List.mem_append.mp hw with hx | hx
  · exact h w hx
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
  exact word_bound _

omit [Fact p.Prime] in
theorem env_len (e : Fin n → ZMod p) (tmp : File) : (env e tmp).length = tmp.length+n := by
  simp [env]

omit [Fact p.Prime] in
theorem file_env_cons (e : Fin n → ZMod p) (tmp r : File) (w : Word) :
    file p (env e (w::tmp)) r = w :: file p (env e tmp) r := rfl

omit [Fact p.Prime] in
theorem env_index (e : Fin n → ZMod p) (tmp : File) (i : Fin n) :
    (env e tmp)[tmp.length+i.val]'(by rw [env_len]; omega) = word (e i) := by
  simp [env,List.getElem_append_right]

def expr : FieldExpr n → ℕ → Fragment
  | .one,_ => unitWord
  | .var i,k => pick (k+i.val)
  | .neg x,k => (expr x k).seq (unary negate (k+n))
  | .inv x,k => (expr x k).seq (unary reciprocal (k+n))
  | .add x y,k => ((expr y k).seq (expr x (k+1))).seq (sum (k+n))
  | .mul x y,k => ((expr y k).seq (expr x (k+1))).seq (product (k+n))

def cost : FieldExpr n → ℕ → ℕ
  | .one,_ => 6
  | .var i,k => 22*(k+i.val)+24
  | .neg x,k => cost x k + (22*(k+n)+100+440)
  | .inv x,k => cost x k + (22*(k+n)+100+258000)
  | .add x y,k => cost y k + cost x (k+1) + (22*(k+n)+3800)
  | .mul x y,k => cost y k + cost x (k+1) + (22*(k+n)+9000)

theorem expression (hp : 2 < p) (e : Fin n → ZMod p) (x : FieldExpr n)
    (tmp r : File) (h : Small p tmp) :
    Cubic p (expr x tmp.length) (file p (env e tmp) r)
      (word (x.eval e) :: file p (env e tmp) r) (cost x tmp.length) := by
  have he := env_small e h
  induction x generalizing tmp with
  | one => exact one_ok _ _
  | var i =>
    have hv := small_pick he (tmp.length+i.val) (by rw [env_len]; omega) r
    rw [env_index] at hv
    exact hv
  | neg x ih =>
    have ht := minus_ok he (x.eval e) r
    rw [env_len] at ht
    simp only [expr,cost,FieldExpr.eval]
    exact (ih tmp h he).seq ht
  | inv x ih =>
    have ht := inverse_ok hp he (x.eval e) r
    rw [env_len] at ht
    simp only [expr,cost,FieldExpr.eval]
    exact (ih tmp h he).seq ht
  | add x y ih jh =>
    have hy := h.cons (word_bound (y.eval e))
    have ht := sum_ok he (x.eval e) (y.eval e) r
    rw [env_len] at ht
    have hi := ih _ hy (env_small e hy)
    rw [file_env_cons,List.length_cons] at hi
    simp only [expr,cost,FieldExpr.eval]
    exact ((jh tmp h he).seq hi).seq ht
  | mul x y ih jh =>
    have hy := h.cons (word_bound (y.eval e))
    have ht := product_ok he (x.eval e) (y.eval e) r
    rw [env_len] at ht
    have hi := ih _ hy (env_small e hy)
    rw [file_env_cons,List.length_cons] at hi
    simp only [expr,cost,FieldExpr.eval]
    exact ((jh tmp h he).seq hi).seq ht

#print axioms expression
end CDHDLog.Machine.Public.Explicit
