import StackMoves

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5. Public binary arithmetic. Increment consumes the initial run of ones
and writes a carry, even if the input is zero or a power of two minus one.
-/
noncomputable section
namespace CDHDLog.Machine.Public.Bits

def carry (i j : Tape) := branch i id (fun b => if b then write j false else pass i)

def increment (i j : Tape) := ((carry i j).seq (write i true)).seq (move j i)

variable {i j : Tape} (h : i ≠ j) (x : Stacks)
include h

theorem carry_ok (n : ℕ) (bs : List Bool) :
    ∃ (k : ℕ) (l : List Bool), k ≤ n.bits.length ∧
      (n+1).bits = List.replicate k false ++ true :: l ∧
      BitEffect (carry i j) (pair x i j n.bits bs)
        (pair x i j l (List.replicate k false ++ bs)) (2*n.bits.length+2) := by
  induction n using Nat.binaryRec' generalizing bs with
  | zero =>
    refine ⟨0,[],le_rfl,by simp,?_⟩
    exact (empty (first h x [] bs)).mono (by decide)
  | bit a n hn ih =>
    rw [Nat.bits_append_bit n a hn]
    cases a
    · have hbit : Nat.bit false n + 1 = Nat.bit true n := by simp [Nat.bit]
      rw [hbit,Nat.bits_append_bit _ _ (by simp)]
      refine ⟨0,n.bits,Nat.zero_le _,rfl,?_⟩
      apply BitEffect.mono (t := 1+2) _ (by simp; omega)
      apply exit (first h x (false :: n.bits) bs) rfl
      rw [setFirst h]
      exact pass_ok _ _
    · have hbit : Nat.bit true n + 1 = Nat.bit false (n+1) := by simp [Nat.bit]; omega
      rw [hbit,Nat.bits_append_bit _ _ (by simp),List.length_cons]
      obtain ⟨k,l,hk,hl,hr⟩ := ih (false::bs)
      refine ⟨k+1,l,by omega,?_,?_⟩
      · rw [hl,List.replicate_succ,List.cons_append]
      · rw [List.replicate_succ',List.append_assoc,List.singleton_append]
        apply BitEffect.mono (t := 1+(1+(2*n.bits.length+2))) _ (by omega)
        apply repeat_step (first h x (true :: n.bits) bs) rfl _ hr
        rw [setFirst h]
        exact push_right x n.bits bs i j false

theorem increment_ok (n : ℕ) :
    BitEffect (increment i j) (pair x i j n.bits []) (pair x i j (n+1).bits [])
      (4*n.bits.length+4) := by
  obtain ⟨k,l,hk,hl,hr⟩ := carry_ok h x n []
  rw [List.append_nil] at hr
  have he := (hr.seq (push_left h x l _ true)).seq (reverse_back h x _ _)
  rw [List.reverse_replicate,List.length_replicate,← hl] at he
  exact he.mono (by omega)

#print axioms increment_ok
end CDHDLog.Machine.Public.Bits
