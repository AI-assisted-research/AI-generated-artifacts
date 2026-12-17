import Subtraction
import WordFold

/-! Public one-step modular arithmetic on the variable-length register file. -/
noncomputable section
namespace CDHDLog.Machine.Public.Bits.Regs

theorem bits_mono {m n : ℕ} (hm : m ≤ n) : m.bits.length ≤ n.bits.length := by
  rw [Nat.size_eq_bits_len,Nat.size_eq_bits_len]
  exact Nat.size_le.mpr (lt_of_le_of_lt hm (Nat.size_le.mp le_rfl))

def reduceStep :=
  (((((pick 1).seq (pick 1)).seq (pop 3 1)).seq (pop 3 0)).seq sub).seq
    (dispatch 2 fun c => if c.getD false then erase.seq (push 1 3) else pass 0)

theorem reduceStep_ok (n p : ℕ) (hn : n < 2 * p) (r : File) :
    BitEffect reduceStep (atRest (n.bits :: p.bits :: r)) (atRest ((n%p).bits :: p.bits :: r))
      (65*(n.bits.length+p.bits.length+1)) := by
  have hc := (((((pick_ok [n.bits] p.bits r).seq (pick_ok [p.bits] n.bits (p.bits::r))).seq
    (read1 n.bits [] [] _)).seq (read0 p.bits n.bits [] _)).seq
    (sub_ok p n (encode (n.bits::p.bits::r))))
  simp only [load] at hc
  apply BitEffect.mono (hc.seq (b := dispatch 2 fun c =>
      if c.getD false then erase.seq (push 1 3) else pass 0)
    (u := 1+(9*n.bits.length+6)) ?_) (by omega)
  apply dispatch_cons (b:=decide (p ≤ n)) (l:=[]) rfl
  rw [set2]
  by_cases hp : p ≤ n
  · have he : n%p = n-p := by
      rw [Nat.mod_eq_sub_mod hp,Nat.mod_eq_of_lt (by omega)]
    rw [he,decide_eq_true hp]
    exact ((erase_ok n.bits (n-p).bits [] (p.bits::r)).seq
      (write1 (n-p).bits [] [] _)).mono (by have := bits_mono (Nat.sub_le n p); omega)
  · rw [decide_eq_false hp,Nat.mod_eq_of_lt (by omega : n < p),Nat.sub_eq_zero_of_le (by omega : n ≤ p)]
    exact (pass_ok (atRest (n.bits::p.bits::r)) 0).mono (by omega)

def exchange := (((pop 3 0).seq (pop 3 1)).seq (push 0 3)).seq (push 1 3)

theorem exchange_ok (a b : Word) (r : File) :
    BitEffect exchange (atRest (a::b::r)) (atRest (b::a::r))
      (6*a.length+6*b.length+10) :=
  ((((read0 a [] [] _).seq (read1 b a [] r)).seq (write0 a b [] r)).seq
    (write1 b [] [] _)).mono (by omega)

def digit (v : Bool) :=
  ((pop 3 0).seq (dispatch 0 fun h =>
    match h with
    | none => if v then write 0 true else pass 0
    | some x => (write 0 x).seq (write 0 v))).seq (push 0 3)

theorem bit_length (v : Bool) (x : ℕ) :
    (Nat.bit v x).bits.length ≤ x.bits.length + 1 := by
  by_cases hz : x = 0
  · subst x; cases v <;> decide
  · rw [Nat.bits_append_bit x v (by intro h; contradiction),List.length_cons]

theorem digit_ok (v : Bool) (x : ℕ) (r : File) :
    BitEffect (digit v) (atRest (x.bits::r)) (atRest ((Nat.bit v x).bits::r))
      (6*x.bits.length+11) := by
  let body := fun h : Option Bool =>
    match h with
    | none => if v then write 0 true else pass 0
    | some b => (write 0 b).seq (write 0 v)
  have he : BitEffect (dispatch 0 body) (words x.bits [] [] (encode r))
      (words (Nat.bit v x).bits [] [] (encode r)) (1+2) := by
    by_cases hz : x = 0
    · subst x
      apply dispatch_nil rfl
      cases v
      · exact pass_ok _ _
      · have hh := write_ok 0 true (words [] [] [] (encode r))
        rw [set0] at hh
        exact hh.mono (by decide)
    · rw [Nat.bits_append_bit x v (by intro h; contradiction)]
      have hn : x.bits ≠ [] := by
        intro h
        have hh : x < 2^0 := Nat.size_le.mp (by rw [← Nat.size_eq_bits_len,h]; exact le_rfl)
        omega
      obtain ⟨b,l,hb⟩ := List.exists_cons_of_ne_nil hn
      rw [hb]
      apply dispatch_cons (b:=b) (l:=l) rfl
      rw [set0]
      have h₁ := write_ok 0 b (words l [] [] (encode r))
      have h₂ := write_ok 0 v (words (b::l) [] [] (encode r))
      rw [set0] at h₁ h₂
      exact h₁.seq h₂
  exact (((read0 x.bits [] [] r).seq he).seq (write0 _ [] [] r)).mono
    (by have := bit_length v x; omega)

#print axioms reduceStep_ok
#print axioms digit_ok
end CDHDLog.Machine.Public.Bits.Regs
