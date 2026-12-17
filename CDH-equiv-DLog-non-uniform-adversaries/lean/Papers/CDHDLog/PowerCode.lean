import MachineCode
import Implicit

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5.1. A fixed-size fragment for powering hidden values. It reads a public
exponent in most-significant-bit order from a selected bit stack. It never
accesses the underlying exponent of the hidden group element.
-/
noncomputable section
namespace CDHDLog.Machine

/-- Input is the label of field one on main, and the base on aux.
The output stack begins with the original base followed by its power.
Execution then continues from any designated continuation address j. -/
def powerCode (b : Tape) (i j : ℕ) : Program :=
  [.read b (i+9) (i+1) (i+3), .copy (i+2), .query i, .copy (i+4),
   .query (i+5), .restore (i+6), .copy (i+7), .save (i+8), .query i, .restore j]

variable {p : ℕ} [Fact p.Prime] (P : Presentation p)
  (x : ZMod p) (b : Tape) (bits : Tape → List Bool) (xs ys : List P.G)
  {code : Program} {i j : ℕ}

local instance : Group P.G := P.group
private def powerState (i : ℕ) (bs : List Bool) (n q : ℕ) : State P.G :=
  {pc := i, bits := Function.update bits b bs, main := P.label (x^n) :: xs,
   aux := P.label x :: ys, queries := q}

private theorem digit (h : At code i (powerCode b i j)) (a : Bool)
    (bs : List Bool) (n q : ℕ) :
    ∃ t ≤ 7, ∃ d ≤ 2,
      run P .forward code (powerState P x b bits xs ys i (a::bs) n q) t =
        some (powerState P x b bits xs ys i bs (Nat.bit a n) (q+d)) := by
  unfold powerCode at h
  cases a
  · refine ⟨3,by decide,1,by decide,?_⟩
    simp only [run,Function.iterate_succ_apply,Function.iterate_zero_apply,step,
      powerState,Bind.bind,Option.bind,pure,h.head,h.tail.head,h.tail.tail.head,
      Function.update_self,Function.update_idem, Bool.false_eq_true, ite_false,
      Equiv.symm_apply_apply,Nat.bit,cond,two_mul,pow_add]
  · refine ⟨7,by decide,2,le_rfl,?_⟩
    simp only [run,Function.iterate_succ_apply,Function.iterate_zero_apply,step,
      powerState,Bind.bind,Option.bind,pure,h.head,h.tail.tail.tail.head,
      h.tail.tail.tail.tail.head,h.tail.tail.tail.tail.tail.head,
      h.tail.tail.tail.tail.tail.tail.head,h.tail.tail.tail.tail.tail.tail.tail.head,
      h.tail.tail.tail.tail.tail.tail.tail.tail.head,
      Function.update_self,Function.update_idem,ite_true,Equiv.symm_apply_apply,
      Nat.bit,cond,two_mul,pow_succ',pow_add]

private theorem digits (h : At code i (powerCode b i j)) (bs : List Bool) (n q : ℕ) :
    ∃ t ≤ 7*n.bits.length, ∃ d ≤ 2*n.bits.length,
      run P .forward code (powerState P x b bits xs ys i (n.bits.reverse ++ bs) 0 q) t =
        some (powerState P x b bits xs ys i bs n (q+d)) := by
  induction n using Nat.binaryRec' generalizing bs with
  | zero => exact ⟨0,Nat.zero_le _,0,Nat.zero_le _,rfl⟩
  | bit a n hn ih =>
    obtain ⟨t,ht,d,hd,he⟩ := ih (a::bs)
    obtain ⟨t',ht',d',hd',he'⟩ := digit P x b bits xs ys h a bs n (q+d)
    rw [Nat.bits_append_bit n a hn,List.length_cons,List.reverse_cons,List.append_assoc,
      List.singleton_append]
    refine ⟨t+t',by omega,d+d',by omega,?_⟩
    rw [← add_assoc]
    exact seq_run P he he'

/-- The subroutine consumes all the exponent bits, preserves the remaining
tapes and stack tails, and charges at most two queries per bit. -/
theorem power_run (h : At code i (powerCode b i j)) (n q : ℕ) :
    ∃ t ≤ 7*n.bits.length+2, ∃ d ≤ 2*n.bits.length,
      run P .forward code
        {pc := i, bits := Function.update bits b n.bits.reverse, main := P.g :: xs,
         aux := P.label x :: ys, queries := q} t =
      some {pc := j, bits := Function.update bits b [],
            main := P.label x :: P.label (x^n) :: xs, aux := ys, queries := q+d} := by
  obtain ⟨t,ht,d,hd,he⟩ := digits P x b bits xs ys h [] n q
  have he1 : P.label 1 = P.g := by rw [P.power,ZMod.val_one,pow_one]
  simp only [powerState,List.append_nil,pow_zero,he1] at he
  refine ⟨t+2,by omega,d,hd,seq_run P he ?_⟩
  unfold powerCode at h
  simp only [run,Function.iterate_succ_apply,Function.iterate_zero_apply,step,
    Bind.bind,Option.bind,pure,h.head,h.tail.tail.tail.tail.tail.tail.tail.tail.tail.head,
    Function.update_self]

theorem invert_run (h : At code i (powerCode b i j)) (hx : x ≠ 0) (q : ℕ) :
    ∃ t ≤ 7*ell p+2, ∃ d ≤ 2*ell p,
      run P .forward code
        {pc := i, bits := Function.update bits b (p-2).bits.reverse, main := P.g :: xs,
         aux := P.label x :: ys, queries := q} t =
      some {pc := j, bits := Function.update bits b [],
            main := P.label x :: P.label x⁻¹ :: xs, aux := ys, queries := q+d} := by
  obtain ⟨t,ht,d,hd,he⟩ := power_run P x b bits xs ys h (p-2) q
  have hp := (Fact.out : p.Prime).one_lt
  have hb : (p-2).bits.length ≤ ell p := by
    rw [Nat.size_eq_bits_len,Nat.size_le]
    exact (show p-2 < p by omega).trans_le (Nat.le_pow_clog (by decide : 1 < 2) p)
  have he' : P.label (x^(p-2)) = P.label x⁻¹ :=
    (Implicit.power_correct P x (p-2)).1.symm.trans (Implicit.inversion P x hx).1
  rw [he'] at he
  exact ⟨t,by omega,d,by omega,he⟩

#print axioms power_run
#print axioms invert_run
end CDHDLog.Machine
