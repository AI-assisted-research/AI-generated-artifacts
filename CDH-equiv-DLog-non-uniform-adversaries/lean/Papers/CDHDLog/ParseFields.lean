import ReadAdvice

/-! Decode arbitrary little-endian bit strings, including zero padding,
into canonical field elements. No promise of canonical advice is needed. -/
noncomputable section
namespace CDHDLog.Machine.Public.Bits.Regs
open Circuits

theorem reduce_word_ok (a : Word) (p : ℕ) (hp : 0 < p) (r : File) :
    BitEffect reduce (atRest (a::p.bits::r)) (atRest ((decode a%p).bits::p.bits::r))
      (320 * (a.length+p.bits.length+1)^2) := by
  let R := fun x : ℕ => x.bits::p.bits::r
  let ok := fun k x : ℕ => k ≤ a.length ∧ x < p
  let C := 300 * (a.length+p.bits.length+1)
  have iteration (v : Bool) (x : ℕ) (tail : Word) (h : ok (tail.length+1) x) :
      ok tail.length (bitMod p x v) ∧
      BitEffect (modBody v) (atRest (tail :: R x)) (atRest (tail :: R (bitMod p x v))) C := by
    obtain ⟨hl,hx⟩ := h
    exact ⟨⟨by omega,Nat.mod_lt _ hp⟩,(modBody_ok v x p hx tail r).mono (by unfold C; omega)⟩
  have ht := fold_ok R (bitMod p) ok iteration a.reverse (0%p)
    ⟨by simp, Nat.mod_lt _ hp⟩
  rw [List.reverse_reverse,List.length_reverse,fold_mod,List.foldl_reverse,Nat.zero_mod] at ht
  unfold C at ht
  apply (((insertAcc_ok a (p.bits::r)).seq ht).mono)
  nlinarith [Nat.zero_le (a.length*p.bits.length),Nat.zero_le (p.bits.length^2)]

def canonical (p : ℕ) (a : Word) : Word := ((decode a : ZMod p).val).bits

theorem canonical_le {p : ℕ} (hp : 0 < p) (a : Word) : (canonical p a).length ≤ p.bits.length := by
  unfold canonical
  rw [ZMod.val_natCast]
  exact bits_mono (Nat.mod_lt _ hp).le

def normalizeAt (k : ℕ) :=
  (((((pick 0).seq (pick (k+2))).seq reduce).seq exchange).seq erase).seq (replace (k+1))

theorem normalizeAt_ok {p : ℕ} (hp : 0 < p) (a : Word) (ha : a.length = p.bits.length)
    (u r : File) (hu : load u ≤ 3*(6*p.bits.length+5)) :
    BitEffect (normalizeAt u.length) (atRest (p.bits::(u++a::r)))
      (atRest (p.bits::(u++canonical p a::r))) (1800*(p.bits.length+1)^2) := by
  have h₁ := pick_ok [] p.bits (u++a::r)
  have h₂ := pick_ok (p.bits::p.bits::u) a r
  have h₃ := reduce_word_ok a p hp (p.bits::(u++a::r))
  have he : (decode a%p).bits = canonical p a := by rw [canonical,ZMod.val_natCast]
  rw [he] at h₃
  have h₄ := exchange_ok (canonical p a) p.bits (p.bits::(u++a::r))
  have h₅ := erase_ok p.bits [] [] (canonical p a::p.bits::(u++a::r))
  have h₆ := replace_ok (p.bits::u) a (canonical p a) r
  have ht := (((((h₁.seq h₂).seq h₃).seq h₄).seq h₅).seq h₆)
  simp only [load,List.length_cons,ha] at ht
  exact ht.mono (by nlinarith [canonical_le hp a])

def normalizeFields := (((normalizeAt 3).seq (normalizeAt 2)).seq (normalizeAt 1)).seq (normalizeAt 0)

theorem normalizeFields_ok {p : ℕ} (hp : 0 < p) (a b c d : Word)
    (ha : p.bits.length = a.length) (hb : p.bits.length = b.length)
    (hc : p.bits.length = c.length) (hd : p.bits.length = d.length) :
    BitEffect normalizeFields (atRest [p.bits,a,b,c,d])
      (atRest [p.bits,canonical p a,canonical p b,canonical p c,canonical p d])
      (7200*(p.bits.length+1)^2) := by
  have h₁ := normalizeAt_ok hp d hd.symm [a,b,c] [] (by simp only [load]; omega)
  have h₂ := normalizeAt_ok hp c hc.symm [a,b] [canonical p d] (by simp only [load]; omega)
  have h₃ := normalizeAt_ok hp b hb.symm [a] [canonical p c,canonical p d] (by simp only [load]; omega)
  have h₄ := normalizeAt_ok hp a ha.symm [] [canonical p b,canonical p c,canonical p d] (by simp only [load]; omega)
  exact (((h₁.seq h₂).seq h₃).seq h₄).mono (by omega)

#print axioms normalizeFields_ok
end CDHDLog.Machine.Public.Bits.Regs
