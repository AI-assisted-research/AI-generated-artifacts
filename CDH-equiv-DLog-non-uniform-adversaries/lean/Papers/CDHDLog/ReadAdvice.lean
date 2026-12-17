import Decisions
import Advice

/-! Initial scan of the four fixed-width advice fields. For odd primes
the binary order word is an exact ruler for each coefficient. -/
noncomputable section
namespace CDHDLog.Machine.Public.Bits.Regs

theorem order_length {p : ℕ} [Fact p.Prime] (hp : 2 < p) : p.bits.length = ell p := by
  rw [Nat.size_eq_bits_len]
  apply le_antisymm
  · rw [Nat.size_le]
    have hn := Nat.le_pow_clog (by decide : 1 < 2) p
    have hh : p ≠ 2 ^ ell p := by
      intro he
      have hd := (Fact.out : p.Prime).dvd_of_dvd_pow (dvd_of_eq he)
      have := Nat.le_of_dvd (by decide : 0 < 2) hd
      omega
    exact lt_of_le_of_ne hn hh
  · exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.size_le.mp le_rfl).le

def scanField := branch 0 (fun _ => true) fun b =>
  (write 2 b).seq (branch 1 (fun _ => false) fun d => (write 3 d).seq (write 3 true))

theorem scanField_ok (a b : Word) (h : a.length = b.length) (s c t : Word) :
    BitEffect scanField (words a (b++s) c t)
      (words [] s (a.reverse++c) (tagged b.reverse ++ t)) (5*a.length+1) := by
  induction a generalizing b c t with
  | nil =>
    have : b = [] := List.length_eq_zero_iff.mp h.symm
    subst b
    exact empty rfl
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      have hw := write_ok 2 x (words a ((y::b)++s) c t)
      rw [set2] at hw
      have h₁ := write_ok 3 y (words a (b++s) (x::c) t)
      rw [set3] at h₁
      have h₂ := write_ok 3 true (words a (b++s) (x::c) (y::t))
      rw [set3] at h₂
      have he : tagged (y::b).reverse ++ t = tagged b.reverse ++ true :: y :: t := by simp [tagged]
      rw [he,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
        show 5*(a.length+1)+1 = 1+((1+(1+2))+(5*a.length+1)) by omega]
      apply repeat_step (bit:=x) (tail:=a) rfl rfl _ (ih b h (x::c) (true::y::t))
      rw [set0]
      apply hw.seq
      apply exit (bit:=y) (tail:=b++s) rfl rfl
      rw [set1]
      exact h₁.seq h₂

def field := ((write 3 false).seq scanField).seq (move 2 0)

theorem field_ok (a b : Word) (h : a.length = b.length) (s : Word) (r : File) :
    BitEffect field (words a (b++s) [] (encode r)) (words a s [] (encode (b::r)))
      (7*a.length+3) := by
  have hw := write_ok 3 false (words a (b++s) [] (encode r))
  rw [set3] at hw
  have hs := scanField_ok a b h s [] (false::encode r)
  rw [List.append_nil] at hs
  have hm := reverse_into (i:=2) (j:=0) (by decide) (words [] s [] (encode (b::r))) a.reverse []
  rw [pair,set2,set0,pair,set2,set0,List.reverse_reverse,List.append_nil,List.length_reverse] at hm
  exact ((hw.seq hs).seq hm).mono (by omega)

def unpack := (((field.seq field).seq field).seq field).seq (push 0 3)

theorem unpack_ok (p : ℕ) (a b c d : Word)
    (ha : p.bits.length = a.length) (hb : p.bits.length = b.length)
    (hc : p.bits.length = c.length) (hd : p.bits.length = d.length) :
    BitEffect unpack (inputs p (d++(c++(b++(a++[])))))
      (atRest [p.bits,a,b,c,d]) (31*p.bits.length+14) := by
  have hh := ((((field_ok _ _ hd _ []).seq (field_ok _ _ hc _ [d])).seq
    (field_ok _ _ hb _ [c,d])).seq (field_ok _ _ ha [] [b,c,d])).seq (write0 _ [] [] _)
  have he (σ : Word) : inputs p σ = words p.bits σ [] [] := by
    funext k
    fin_cases k <;> rfl
  rw [he]
  exact hh.mono (by omega)

#print axioms unpack_ok
end CDHDLog.Machine.Public.Bits.Regs
