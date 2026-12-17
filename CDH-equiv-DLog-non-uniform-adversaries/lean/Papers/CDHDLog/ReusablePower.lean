import StackCode
import Implicit

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5.1. A fixed-size exponentiation loop restoring the public exponent.
Bit stack 2 is most-significant-bit first and bit stack 3 is scratch.
The program never exposes the hidden field element as a bit string.
-/
noncomputable section
namespace CDHDLog.Machine

def reusablePower : Block := fun i =>
  [.read 2 (i+11) (i+1) (i+4),
   .put 3 false (i+2),.copy (i+3),.query i,
   .put 3 true (i+5),.copy (i+6),.query (i+7),.restore (i+8),
   .copy (i+9),.save (i+10),.query i,
   .read 3 (i+14) (i+12) (i+13),.put 2 false (i+11),.put 2 true (i+11),
   .restore (i+15),.copy (i+16),.invert (i+17),.multiply (i+18),.multiply (i+19)]

/-- Reserve stacks 2 and 3. All other bit stacks are framed through the loop. -/
def tapes (bits : Tape → List Bool) (xs ys : List Bool) (i : Tape) :=
  if i = 2 then xs else if i = 3 then ys else bits i

private theorem tapes2 (bits : Tape → List Bool) (xs ys : List Bool) : tapes bits xs ys 2 = xs := rfl
private theorem tapes3 (bits : Tape → List Bool) (xs ys : List Bool) : tapes bits xs ys 3 = ys := rfl

private theorem update2 (bits : Tape → List Bool) (xs ys zs : List Bool) :
    Function.update (tapes bits xs ys) (2 : Tape) zs = tapes bits zs ys := by
  funext i; fin_cases i <;> rfl
private theorem update3 (bits : Tape → List Bool) (xs ys zs : List Bool) :
    Function.update (tapes bits xs ys) (3 : Tape) zs = tapes bits xs zs := by
  funext i; fin_cases i <;> rfl

variable {p : ℕ} [Fact p.Prime] (P : Presentation p)
  (x : ZMod p) (bits : Tape → List Bool) (xs ys : List P.G)
  {code : Program} {i : ℕ}
local instance : Group P.G := P.group

private def acc (i : ℕ) (bs cs : List Bool) (n q : ℕ) : State P.G :=
  {pc := i, bits := tapes bits bs cs, main := P.label (x^n) :: xs,
   aux := P.label x :: ys, queries := q}

private theorem digit' (h : At code i (reusablePower i)) (a : Bool)
    (bs cs : List Bool) (n q : ℕ) :
    ∃ t ≤ 8, ∃ d ≤ 2,
      run P .forward code (acc P x bits xs ys i (a::bs) cs n q) t =
        some (acc P x bits xs ys i bs (a::cs) (Nat.bit a n) (q+d)) := by
  unfold reusablePower at h
  cases a
  · refine ⟨4,by decide,1,by decide,?_⟩
    simp only [run,Function.iterate_succ_apply,Function.iterate_zero_apply,step,
      acc,Bind.bind,Option.bind,pure,h.head,h.tail.head,h.tail.tail.head,h.tail.tail.tail.head,
      tapes2,tapes3,update2,update3,Bool.false_eq_true,ite_false,ite_true,Equiv.symm_apply_apply,Nat.bit,cond,two_mul,pow_add]

  · refine ⟨8,le_rfl,2,le_rfl,?_⟩
    simp only [run,Function.iterate_succ_apply,Function.iterate_zero_apply,step,
      acc,Bind.bind,Option.bind,pure,h.head,h.tail.tail.tail.tail.head,
      h.tail.tail.tail.tail.tail.head,h.tail.tail.tail.tail.tail.tail.head,
      h.tail.tail.tail.tail.tail.tail.tail.head,h.tail.tail.tail.tail.tail.tail.tail.tail.head,
      h.tail.tail.tail.tail.tail.tail.tail.tail.tail.head,h.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.head,
      tapes2,tapes3,update2,update3,ite_true,Equiv.symm_apply_apply,Nat.bit,cond,two_mul,pow_succ',pow_add]


private theorem digits' (h : At code i (reusablePower i)) (bs : List Bool) (n q : ℕ) :
    ∃ t ≤ 8*n.bits.length, ∃ d ≤ 2*n.bits.length,
      run P .forward code (acc P x bits xs ys i (n.bits.reverse ++ bs) [] 0 q) t =
        some (acc P x bits xs ys i bs n.bits n (q+d)) := by
  induction n using Nat.binaryRec' generalizing bs with
  | zero => exact ⟨0,Nat.zero_le _,0,Nat.zero_le _,rfl⟩
  | bit a n hn ih =>
    obtain ⟨t,ht,d,hd,he⟩ := ih (a::bs)
    obtain ⟨t',ht',d',hd',he'⟩ := digit' P x bits xs ys h a bs n.bits n (q+d)
    rw [Nat.bits_append_bit n a hn,List.length_cons,List.reverse_cons,List.append_assoc,
      List.singleton_append]
    refine ⟨t+t',by omega,d+d',by omega,?_⟩
    rw [← add_assoc]
    exact seq_run P he he'

private theorem rewind (h : At code i (reusablePower i)) (bs cs : List Bool) (n q : ℕ) :
    run P .forward code (acc P x bits xs ys (i+11) bs cs n q) (2*cs.length) =
      some (acc P x bits xs ys (i+11) (cs.reverse ++ bs) [] n q) := by
  induction cs generalizing bs with
  | nil => rfl
  | cons c cs ih =>
    have he : run P .forward code (acc P x bits xs ys (i+11) bs (c::cs) n q) 2 =
        some (acc P x bits xs ys (i+11) (c::bs) cs n q) := by
      unfold reusablePower at h
      have hh := h.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail
      cases c <;> simp only [run,Function.iterate_succ_apply,Function.iterate_zero_apply,step,
        acc,Bind.bind,Option.bind,pure,hh.head,hh.tail.head,hh.tail.tail.head,tapes2,tapes3,update2,update3,Bool.false_eq_true,ite_false,ite_true]
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(cs.length+1) = 2 + 2*cs.length by omega]
    exact seq_run P he (ih _)

theorem reusable_run (h : At code i (reusablePower i)) (n q : ℕ) :
    ∃ t ≤ 10*n.bits.length+7, ∃ d ≤ 2*n.bits.length,
      run P .forward code
        {pc := i, bits := tapes bits n.bits.reverse [], main := P.g :: xs,
         aux := P.label x :: ys, queries := q} t =
      some {pc := i+19, bits := tapes bits n.bits.reverse [],
            main := P.label (x^n) :: xs, aux := ys, queries := q+d} := by
  obtain ⟨t,ht,d,hd,he⟩ := digits' P x bits xs ys h [] n q
  have he1 : P.label 1 = P.g := by rw [P.power,ZMod.val_one,pow_one]
  have hw := rewind P x bits xs ys h [] n.bits n (q+d)
  unfold reusablePower at h
  have h₁ := h.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail
  have h₂ := h₁.tail.tail.tail
  have hstep : run P .forward code (acc P x bits xs ys i [] n.bits n (q+d)) 1 =
      some (acc P x bits xs ys (i+11) [] n.bits n (q+d)) := by
    change step P .forward code (acc P x bits xs ys i [] n.bits n (q+d)) = _
    unfold step acc
    simp only [tapes2,h.head,Bind.bind,Option.bind,pure]

  have hrun := seq_run P (seq_run P he hstep) hw
  simp only [acc,List.append_nil,pow_zero,he1] at hrun
  refine ⟨t+1+2*n.bits.length+6, by omega,d,hd,seq_run P hrun ?_⟩
  simp only [run,Function.iterate_succ_apply,Function.iterate_zero_apply,step,
    Bind.bind,Option.bind,pure,tapes3,h₁.head,h₂.head,h₂.tail.head,h₂.tail.tail.head,
    h₂.tail.tail.tail.head,h₂.tail.tail.tail.tail.head,inv_mul_cancel,one_mul]

#print axioms reusable_run
end CDHDLog.Machine
