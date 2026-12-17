import RawOutput

/-! Extract the first affine coordinate and divide by the retained
multiplier. Only the now-public pair enters this computation. -/
noncomputable section
namespace CDHDLog.Machine.Public.Explicit
open Bits Bits.Regs CantorCode Polynomial

def extractResult : Fin 1 → Decision 15 :=
  fun _ => .leaf (.mul (.neg (.var 10)) (.inv (.var 0)))

def outputValue := ((expose 15).seq (transfer extractResult)).seq emitResult

def outputTime (l : ℕ) :=
  350*(l+1)^3 + transferCost extractResult*(l+1)^3 + 140*(l+1)^2

variable {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (a : Fin 4 → ZMod p) (B : Reduced (quintic a)) (r x y : ZMod p)

omit [Fact p.Prime] in
theorem prepend_frame {n : ℕ} (e : Fin n → ZMod p) :
    frame (Fin.cons r e) = word r::frame e := by
  simp only [frame,env,List.nil_append,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,List.cons_append]

theorem extractResult_eval (hr : r ≠ 0) (hy : y^2 = (quintic a).eval (r*x)) :
    frame (Bank.eval extractResult (Fin.cons r (pack a B (affine _ _ _ hy)))) = [word x,p.bits] := by
  have he : Bank.eval extractResult (Fin.cons r (pack a B (affine _ _ _ hy))) 0 = x := by
    change -((affine _ _ _ hy).u.coeff 0) * r⁻¹ = x
    simp [affine]
    rw [mul_right_comm,mul_inv_cancel₀ hr,one_mul]
  simp only [frame,env,List.nil_append,List.ofFn_succ,List.ofFn_zero,he,List.cons_append]

include hp in
theorem outputValue_ok (hr : r ≠ 0) (hy : y^2 = (quintic a).eval (r*x)) :
    BitEffect outputValue
      (atRest (frame (pack a B (affine _ _ _ hy)) ++ (word r::params a)))
      (words [] [] [] x.val.bits) (outputTime (ell p)) := by
  let e := pack a B (affine _ _ _ hy)
  have he := expose_ok (frame e) (word r) (params a)
  rw [frame_size] at he
  have hm := transfer_update hp extractResult (Fin.cons r e) (params a)
  unfold Cubic weight at hm
  rw [prepend_frame,extractResult_eval a B r x y hr hy,order_length hp] at hm
  apply BitEffect.seq _ (emitResult_ok hp a x)
  apply BitEffect.seq _ hm
  apply he.mono
  have hl := frame_load e
  unfold weight at hl
  rw [order_length hp] at hl
  have := (word_bound r).trans_eq (order_length hp)
  have : ell p+1 ≤ (ell p+1)^3 := Nat.le_self_pow (by decide) _
  omega

#print axioms outputValue_ok
end CDHDLog.Machine.Public.Explicit
