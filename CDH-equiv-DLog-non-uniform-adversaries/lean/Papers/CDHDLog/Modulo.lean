import ModStep

/-! Binary modular reduction. Consume n most significant bit first,
maintaining the remainder in a register bounded by the modulus. -/
noncomputable section
namespace CDHDLog.Machine.Public.Bits.Regs

def bitMod (p x : ℕ) (v : Bool) := Nat.bit v x % p

theorem fold_mod (p : ℕ) (a : Word) (x : ℕ) :
    a.foldl (bitMod p) (x%p) = a.foldl (fun u b => Nat.bit b u) x % p := by
  induction a generalizing x with
  | nil => rfl
  | cons v a ih =>
    have hh : bitMod p (x%p) v = Nat.bit v x % p := by
      unfold bitMod
      rw [Nat.bit_val,Nat.bit_val]
      simp [Nat.add_mod,Nat.mul_mod]
    rw [List.foldl_cons,hh,ih,List.foldl_cons]

def modBody (v : Bool) :=
  (((((((exchange.seq (pick 2)).seq exchange).seq (digit v)).seq reduceStep).seq
    exchange).seq erase).seq exchange)

theorem modBody_ok (v : Bool) (x p : ℕ) (h : x < p) (tail : Word) (r : File) :
    BitEffect (modBody v) (atRest (tail::x.bits::p.bits::r))
      (atRest (tail::(bitMod p x v).bits::p.bits::r))
      (300*(tail.length+p.bits.length+1)) := by
  have hn : Nat.bit v x < 2*p := by rw [Nat.bit_val]; cases v <;> simp <;> omega
  have h₁ := exchange_ok tail x.bits (p.bits::r)
  have h₂ := pick_ok [x.bits,tail] p.bits r
  have h₃ := exchange_ok p.bits x.bits (tail::p.bits::r)
  have h₄ := digit_ok v x (p.bits::tail::p.bits::r)
  have h₅ := reduceStep_ok _ _ hn (tail::p.bits::r)
  have h₆ := exchange_ok (bitMod p x v).bits p.bits (tail::p.bits::r)
  have h₇ := erase_ok p.bits [] [] ((bitMod p x v).bits::tail::p.bits::r)
  have h₈ := exchange_ok (bitMod p x v).bits tail (p.bits::r)
  have ht := (((((((h₁.seq h₂).seq h₃).seq h₄).seq h₅).seq h₆).seq h₇).seq h₈)
  simp only [load] at ht
  have hh := bits_mono h.le
  have hr := bits_mono (show bitMod p x v ≤ p from (Nat.mod_lt _ (by omega : 0 < p)).le)
  have hb := bit_length v x
  exact ht.mono (by omega)

def insertAcc := ((pop 3 0).seq (write 3 false)).seq (push 0 3)

theorem insertAcc_ok (a : Word) (r : File) :
    BitEffect insertAcc (atRest (a::r)) (atRest (a::[]::r)) (6*a.length+6) := by
  have hh := write_ok 3 false (words a [] [] (encode r))
  rw [set3] at hh
  exact (((read0 a [] [] r).seq hh).seq (write0 a [] [] ([]::r))).mono (by omega)

def reduce := insertAcc.seq (fold modBody)

theorem reduce_ok (n p : ℕ) (hp : 0 < p) (r : File) :
    BitEffect reduce (atRest (n.bits::p.bits::r)) (atRest ((n%p).bits::p.bits::r))
      (320 * (n.bits.length+p.bits.length+1)^2) := by
  let R := fun x : ℕ => x.bits::p.bits::r
  let ok := fun k x : ℕ => k ≤ n.bits.length ∧ x < p
  let C := 300 * (n.bits.length+p.bits.length+1)
  have iteration (v : Bool) (x : ℕ) (tail : Word) (h : ok (tail.length+1) x) :
      ok tail.length (bitMod p x v) ∧
      BitEffect (modBody v) (atRest (tail :: R x)) (atRest (tail :: R (bitMod p x v))) C := by
    obtain ⟨hl,hx⟩ := h
    exact ⟨⟨by omega,Nat.mod_lt _ hp⟩,(modBody_ok v x p hx tail r).mono (by unfold C; omega)⟩
  have ht := fold_ok R (bitMod p) ok iteration n.bits.reverse (0%p)
    ⟨by simp, Nat.mod_lt _ hp⟩
  rw [List.reverse_reverse,List.length_reverse,fold_mod,binary_fold,Nat.zero_mod] at ht
  unfold C at ht
  apply (((insertAcc_ok n.bits (p.bits::r)).seq ht).mono)
  nlinarith [Nat.zero_le (n.bits.length*p.bits.length),Nat.zero_le (p.bits.length^2)]

#print axioms reduce_ok
end CDHDLog.Machine.Public.Bits.Regs
