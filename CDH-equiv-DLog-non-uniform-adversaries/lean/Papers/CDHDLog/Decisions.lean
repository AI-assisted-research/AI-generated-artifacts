import Modulo

/-! Public decisions on canonical registers and modular negation.
All routines preserve the opaque group stacks. -/
noncomputable section
namespace CDHDLog.Machine.Public.Bits.Regs

def conditional (yes no : Fragment) :=
  (((pop 3 0).seq (pop 3 1)).seq sub).seq (dispatch 2 fun ge =>
    if ge.getD false then dispatch 1 fun nz =>
      if nz.isSome then (clearTape 1).seq no else yes
    else no)

theorem conditional_ok {yes no : Fragment} {y : Stacks} {t : ℕ} (m n : ℕ) (r : File)
    (h : BitEffect (if m=n then yes else no) (atRest r) y t) :
    BitEffect (conditional yes no) (atRest (m.bits::n.bits::r)) y
      (16*(m.bits.length+n.bits.length+1)+t) := by
  have hh := ((read0 m.bits [] [] (n.bits::r)).seq (read1 n.bits _ [] r)).seq
    (sub_ok m n (encode r))
  unfold conditional
  apply BitEffect.mono (t := 3*m.bits.length+3+(3*n.bits.length+3) +
    8*(m.bits.length+n.bits.length+1)+(1+(1+(3*n.bits.length+t)))) _ (by omega)
  apply hh.seq
  apply dispatch_cons (b:=decide (m ≤ n)) (l:=[]) rfl
  rw [set2]
  rcases lt_trichotomy m n with hl|he|hg
  · rw [decide_eq_true hl.le]
    rw [ite_eq_right hl.ne] at h
    have hn : (n-m).bits ≠ [] := by
      intro hz
      have hh : n-m < 2^0 := Nat.size_le.mp (by rw [← Nat.size_eq_bits_len,hz]; exact le_rfl)
      omega
    obtain ⟨b,a,ha⟩ := List.exists_cons_of_ne_nil hn
    rw [ha]
    apply dispatch_cons (b:=b) (l:=a) rfl
    rw [set1]
    have hc := clearTape_ok (atRest r) 1 a
    unfold atRest at hc
    rw [set1,set1] at hc
    exact (hc.seq h).mono (by
      have hh := bits_mono (Nat.sub_le n m)
      rw [ha,List.length_cons] at hh
      omega)
  · subst n
    rw [decide_eq_true le_rfl,Nat.sub_self]
    rw [ite_eq_left rfl] at h
    apply dispatch_nil rfl
    exact h.mono (by omega)
  · rw [decide_eq_false hg.not_ge,Nat.sub_eq_zero_of_le hg.le]
    rw [ite_eq_right hg.ne'] at h
    exact h.mono (by omega)

def diff := ((((pop 3 0).seq (pop 3 1)).seq sub).seq (clearTape 2)).seq (push 1 3)

theorem diff_ok (m n : ℕ) (r : File) :
    BitEffect diff (atRest (m.bits::n.bits::r)) (atRest ((n-m).bits::r))
      (20*(m.bits.length+n.bits.length+1)) := by
  have hh := ((read0 m.bits [] [] (n.bits::r)).seq (read1 n.bits _ [] r)).seq
    (sub_ok m n (encode r))
  have hc := clearTape_ok (words [] (n-m).bits [] (encode r)) 2 [decide (m ≤ n)]
  rw [set2,set2,List.length_singleton] at hc
  exact ((hh.seq hc).seq (write1 (n-m).bits [] [] r)).mono
    (by have := bits_mono (Nat.sub_le n m); omega)

def negate := (((pick 1).seq exchange).seq diff).seq reduceStep

theorem negate_ok (n p : ℕ) (hn : n < p) (r : File) :
    BitEffect negate (atRest (n.bits::p.bits::r)) (atRest (((p-n)%p).bits::p.bits::r))
      (220*(p.bits.length+1)) := by
  have hh := (((pick_ok [n.bits] p.bits r).seq (exchange_ok p.bits n.bits (p.bits::r))).seq
    (diff_ok n p (p.bits::r))).seq (reduceStep_ok _ _ (by omega : p-n < 2*p) r)
  simp only [load] at hh
  exact hh.mono (by have := bits_mono hn.le; have := bits_mono (Nat.sub_le p n); omega)

def exponent := ((((pick 0).seq (write 0 true)).seq (write 0 false)).seq (push 0 3)).seq diff

theorem exponent_ok (p : ℕ) (r : File) :
    BitEffect exponent (atRest (p.bits::r)) (atRest ((p-2).bits::p.bits::r))
      (90*(p.bits.length+1)) := by
  have h₁ := write_ok 0 true (words [] [] [] (encode (p.bits::p.bits::r)))
  rw [set0] at h₁
  have h₂ := write_ok 0 false (words [true] [] [] (encode (p.bits::p.bits::r)))
  rw [set0] at h₂
  have hh := ((((pick_ok [] p.bits r).seq h₁).seq h₂).seq
    (write0 (2:ℕ).bits [] [] (p.bits::p.bits::r))).seq (diff_ok 2 p (p.bits::r))
  simp only [load,show (2:ℕ).bits.length = 2 by decide] at hh
  exact hh.mono (by omega)

#print axioms conditional_ok
#print axioms negate_ok
#print axioms exponent_ok
end CDHDLog.Machine.Public.Bits.Regs
