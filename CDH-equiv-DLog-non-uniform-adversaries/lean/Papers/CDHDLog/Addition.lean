import FullAdder

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5. An actual zero-query binary adder. It uses no padding convention and
returns canonical bits in linear time, with the three other tapes empty.
-/
noncomputable section
namespace CDHDLog.Machine.Public.Bits.Adder

def loop := branch 0 (fun _ => true) step

theorem loop_ok (m n : ℕ) (bs : List Bool) (z : Bool) (tail : List Bool) :
    ∃ (n' : ℕ) (cs : List Bool) (z' : Bool),
      BitEffect loop (words m.bits n.bits bs (z::tail)) (words [] n'.bits cs (z'::tail))
        (5*m.bits.length+1) ∧
      cs.reverse ++ (n'+z'.toNat).bits = bs.reverse ++ (m+n+z.toNat).bits ∧
      cs.length = bs.length + m.bits.length ∧ n'.bits.length ≤ n.bits.length := by
  induction m using Nat.binaryRec' generalizing n bs z with
  | zero =>
    exact ⟨n,bs,z,empty rfl,by rw [zero_add],rfl,le_rfl⟩
  | bit x m hm ih =>
    obtain ⟨n',cs,z',he,hs,hl,hn⟩ :=
      ih n.div2 (low x n.bodd z :: bs) (high x n.bodd z)
    refine ⟨n',cs,z',?_,?_,?_,?_⟩
    · rw [Nat.bits_append_bit m x hm,List.length_cons,show 5*(m.bits.length+1)+1 =
        1+(4+(5*m.bits.length+1)) by omega]
      apply repeat_step (bit := x) (tail := m.bits) (t := 4) rfl rfl _ he
      rw [set0]
      exact step_ok x m.bits n bs z tail
    · rw [hs,List.reverse_cons,List.append_assoc,List.singleton_append,split x m hm]
    · rw [hl,List.length_cons,Nat.bits_append_bit m x hm,List.length_cons]
      omega
    · apply hn.trans
      rw [← (digits_split n).2,List.length_tail]
      omega

def finish := dispatch 3 fun c => if c.getD false then increment 1 0 else pass 1

theorem finish_ok (n : ℕ) (bs : List Bool) (z : Bool) (tail : List Bool) :
    BitEffect finish (words [] n.bits bs (z::tail)) (words [] (n+z.toNat).bits bs tail)
      (4*n.bits.length+5) := by
  rw [show 4*n.bits.length+5 = 1+(4*n.bits.length+4) by omega]
  apply dispatch_cons (b := z) (l := tail) rfl
  rw [set3]
  cases z
  · exact (pass_ok (words [] n.bits bs tail) 1).mono (by omega)
  · have hh := increment_ok (i := 1) (j := 0) (by decide) (words [] [] bs tail) n
    rw [pair,set1,set0,pair,set1,set0] at hh
    exact hh

def add := (((write 3 false).seq loop).seq finish).seq (move 2 1)

theorem add_ok (m n : ℕ) (tail : List Bool) :
    BitEffect add (words m.bits n.bits [] tail) (words [] (m+n).bits [] tail)
      (7*m.bits.length+4*n.bits.length+8) := by
  obtain ⟨n',cs,z',he,hs,hl,hn⟩ := loop_ok m n [] false tail
  have hw := write_ok 3 false (words m.bits n.bits [] tail)
  rw [set3] at hw
  have hr := reverse_back (i := 1) (j := 2) (by decide) (words [] [] [] tail)
    (n'+z'.toNat).bits cs
  rw [pair,set1,set2,pair,set1,set2,hs] at hr
  have ht := ((hw.seq he).seq (finish_ok n' cs z' tail)).seq hr
  rw [List.length_nil] at hl
  exact ht.mono (by omega)

def output := (move 1 0).seq (move 0 3)

theorem output_ok (bs : List Bool) :
    BitEffect output (words [] bs [] []) (words [] [] [] bs) (4*bs.length+2) := by
  let x := words [] [] [] []
  have h₁ := reverse_into (i := 1) (j := 0) (by decide) x bs []
  have h₂ := reverse_into (i := 0) (j := 3) (by decide) x bs.reverse []
  dsimp only [x] at h₁ h₂
  rw [pair,set1,set0,pair,set1,set0,List.append_nil] at h₁
  rw [pair,set0,set3,pair,set0,set3,List.append_nil,List.reverse_reverse,List.length_reverse] at h₂
  exact (h₁.seq h₂).mono (by omega)

theorem add_length (m n : ℕ) :
    (m+n).bits.length ≤ max m.bits.length n.bits.length + 1 := by
  let k := max m.bits.length n.bits.length
  have hm : m < 2 ^ k := Nat.size_le.mp (by rw [← Nat.size_eq_bits_len]; exact le_max_left _ _)
  have hn : n < 2 ^ k := Nat.size_le.mp (by rw [← Nat.size_eq_bits_len]; exact le_max_right _ _)
  rw [Nat.size_eq_bits_len,Nat.size_le,pow_succ]
  change m+n < 2^k * 2
  omega

def adder := assemble (add.seq output).close

theorem machine {p : ℕ} [Fact p.Prime] (P : Presentation p)
    (xs ys : List P.G) (m n : ℕ) :
    ∃ (s : State P.G), run P .forward adder
      {bits := words m.bits n.bits [] [],main := xs,aux := ys}
      (11*m.bits.length+8*n.bits.length+14) = some s ∧
      adder[s.pc]? = some .halt ∧ s.queries = 0 ∧ s.bits 3 = (m+n).bits := by
  have h := (add_ok m n []).seq (output_ok (m+n).bits)
  have ht := h.mono (show _ ≤ 11*m.bits.length+8*n.bits.length+14 by
    have := add_length m n
    omega)
  obtain ⟨s,hr,hh,hq,ho⟩ := (ht p P xs ys).machine
  exact ⟨s,hr,hh,Nat.eq_zero_of_le_zero hq,ho⟩

#print axioms machine
end CDHDLog.Machine.Public.Bits.Adder
