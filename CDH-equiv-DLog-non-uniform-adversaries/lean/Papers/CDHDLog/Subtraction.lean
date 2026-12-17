import SubSteps

/-! Public binary subtraction with comparison on the forward stack machine.
Tape 1 receives the canonical truncated difference. Tape 2 receives
the no-underflow flag. Tape 3 is preserved on arbitrary input. -/
noncomputable section
namespace CDHDLog.Machine.Public.Bits
namespace Subtractor

def borrow (x y z : Bool) := Adder.high x (!y) z

theorem digits (m n : ℕ) (y z : Bool) :
    (m + z.toNat ≤ Nat.bit y n ↔ m.div2 + (borrow m.bodd y z).toNat ≤ n) ∧
    (m + z.toNat ≤ Nat.bit y n →
      Nat.bit y n - (m + z.toNat) =
        Nat.bit (Adder.low m.bodd y z) (n - (m.div2 + (borrow m.bodd y z).toNat))) := by
  have hm := Nat.bodd_add_div2 m
  rw [Nat.bit_val,Nat.bit_val]
  cases y <;> cases z <;> cases h : m.bodd <;> rw [h] at hm <;>
    simp [Adder.low,borrow,Adder.high] at hm ⊢ <;> omega

def step (y : Bool) : Fragment :=
  dispatch 0 fun x =>
    dispatch 3 fun z =>
      (write 2 (Adder.low (x.getD false) y (z.getD false))).seq
        (write 3 (borrow (x.getD false) y (z.getD false)))

theorem step_ok (y : Bool) (m : ℕ) (a c : List Bool) (z : Bool) (tail : List Bool) :
    BitEffect (step y) (words m.bits a c (z::tail))
      (words m.div2.bits a (Adder.low m.bodd y z :: c) (borrow m.bodd y z::tail)) 4 := by
  apply dispatch_ok (t := 3)
  change BitEffect (dispatch 3 _) (Function.update (words m.bits a c (z::tail)) (0:Tape) m.bits.tail) _ _
  rw [set0,(digits_split m).2]
  apply dispatch_cons (b := z) (l := tail) (t := 2) rfl
  rw [set3]
  have hw := write_ok 2 (Adder.low m.bodd y z) (words m.div2.bits a c tail)
  rw [set2] at hw
  have hu := write_ok 3 (borrow m.bodd y z) (words m.div2.bits a (Adder.low m.bodd y z :: c) tail)
  rw [set3] at hu
  rw [← (digits_split m).1] at hw hu ⊢
  exact hw.seq hu

def loop := branch 1 (fun _ => true) step

theorem loop_ok (m n : ℕ) (bs : List Bool) (z : Bool) (tail : List Bool) :
    ∃ (m' : ℕ) (cs : List Bool) (z' : Bool),
      BitEffect loop (words m.bits n.bits bs (z::tail)) (words m'.bits [] cs (z'::tail))
        (5*n.bits.length+1) ∧
      (m + z.toNat ≤ n ↔ m' + z'.toNat ≤ 0) ∧
      (m + z.toNat ≤ n → prepend cs 0 = prepend bs (n - (m + z.toNat))) ∧
      cs.length = bs.length + n.bits.length ∧ m'.bits.length ≤ m.bits.length := by
  induction n using Nat.binaryRec' generalizing m bs z with
  | zero =>
    exact ⟨m,bs,z,empty rfl,Iff.rfl,fun _ => by rw [Nat.zero_sub],rfl,le_rfl⟩
  | bit y n hn ih =>
    obtain ⟨m',cs,z',he,hs,hh,hl,hm⟩ :=
      ih m.div2 (Adder.low m.bodd y z :: bs) (borrow m.bodd y z)
    refine ⟨m',cs,z',?_,(digits m n y z).1.trans hs,?_,?_,?_⟩
    · rw [Nat.bits_append_bit n y hn,List.length_cons,show 5*(n.bits.length+1)+1 =
        1+(4+(5*n.bits.length+1)) by omega]
      apply repeat_step (bit := y) (tail := n.bits) (t := 4) rfl rfl _ he
      rw [set1]
      exact step_ok y m n.bits bs z tail
    · intro h
      rw [hh ((digits m n y z).1.mp h),prepend,(digits m n y z).2 h]
    · rw [hl,List.length_cons,Nat.bits_append_bit n y hn,List.length_cons]
      omega
    · apply hm.trans
      rw [← (digits_split m).2,List.length_tail]
      omega

end Subtractor

def sub := ((write 3 false).seq Subtractor.loop).seq Subtractor.finish

theorem sub_ok (m n : ℕ) (tail : List Bool) :
    BitEffect sub (words m.bits n.bits [] tail)
      (words [] (n-m).bits [decide (m ≤ n)] tail) (8*(m.bits.length+n.bits.length+1)) := by
  obtain ⟨m',cs,z',he,hc,hd,hl,hm⟩ := Subtractor.loop_ok m n [] false tail
  have hw := write_ok 3 false (words m.bits n.bits [] tail)
  rw [set3] at hw
  have ht := (hw.seq he).seq (Subtractor.finish_ok m' cs tail z')
  simp only [Bool.toNat_false,add_zero,List.length_nil,zero_add,Subtractor.prepend] at hc hd hl
  have hh : (if m'+z'.toNat ≤ 0 then (Subtractor.prepend cs 0).bits else []) = (n-m).bits := by
    by_cases h : m ≤ n
    · rw [ite_eq_left (hc.mp h),hd h]
    · rw [ite_eq_right (mt hc.mpr h),Nat.sub_eq_zero_of_le (by omega)]
      rfl
  rw [hh,← decide_eq_decide.mpr hc] at ht
  exact ht.mono (by omega)

#print axioms sub_ok
end CDHDLog.Machine.Public.Bits
