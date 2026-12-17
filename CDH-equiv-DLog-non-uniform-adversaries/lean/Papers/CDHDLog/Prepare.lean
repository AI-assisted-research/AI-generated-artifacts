import ParseFields

/-! Initial register preparation for the public recovery schedule. -/
noncomputable section
namespace CDHDLog.Machine.Public.Bits.Regs

theorem length_bits (n : ℕ) : n.bits.length ≤ n := by
  rw [Nat.size_eq_bits_len,Nat.size_le]
  exact Nat.lt_two_pow_self

def countBody := (((exchange.seq (pop 3 0)).seq (increment 0 1)).seq (push 0 3)).seq exchange

theorem countBody_ok (x : ℕ) (a : Word) (r : File) :
    BitEffect countBody (atRest (a::x.bits::r)) (atRest (a::(x+1).bits::r))
      (40 * (x + a.length + 1)) := by
  have hh := increment_ok (i:=0) (j:=1) (by decide) (words [] [] [] (encode (a::r))) x
  rw [pair,set0,set1,pair,set0,set1] at hh
  have ht := ((((exchange_ok a x.bits r).seq (read0 x.bits [] [] (a::r))).seq hh).seq
    (write0 (x+1).bits [] [] (a::r))).seq (exchange_ok (x+1).bits a r)
  exact ht.mono (by have := length_bits x; have := length_bits (x+1); omega)

def count := insertAcc.seq (fold (fun _ => countBody))

theorem count_ok (a : Word) (r : File) :
    BitEffect count (atRest (a::r)) (atRest (a.length.bits::r)) (60*(a.length+1)^2) := by
  let R := fun x : ℕ => x.bits::r
  let f := fun (x : ℕ) (_ : Bool) => x+1
  let ok := fun k x : ℕ => k+x = a.length
  have iteration (v : Bool) (x : ℕ) (tail : Word) (h : ok (tail.length+1) x) :
      ok tail.length (f x v) ∧
      BitEffect countBody (atRest (tail :: R x)) (atRest (tail :: R (f x v)))
        (40*(a.length+1)) := by
    unfold ok at h ⊢
    exact ⟨by unfold f; omega,(countBody_ok x tail r).mono (by omega)⟩
  have ht := fold_ok R f ok (body:=fun _ => countBody) iteration a.reverse 0 (by simp [ok])
  have he (l : Word) (k : ℕ) : l.foldl f k = k + l.length := by
    induction l generalizing k with
    | nil => simp
    | cons b l ih =>
      rw [List.foldl_cons,ih,List.length_cons]
      unfold f
      omega
  rw [List.reverse_reverse,he,List.length_reverse,zero_add] at ht
  exact ((insertAcc_ok a r).seq ht).mono (by nlinarith)

def dimensions := ((pick 0).seq count).seq exchange

theorem dimensions_ok (a : Word) (r : File) :
    BitEffect dimensions (atRest (a::r)) (atRest (a::a.length.bits::r))
      (100*(a.length+1)^2) := by
  have hh := ((pick_ok [] a r).seq (count_ok a (a::r))).seq (exchange_ok a.length.bits a r)
  simp only [load] at hh
  exact hh.mono (by nlinarith [length_bits a.length])

def prepare := (unpack.seq normalizeFields).seq dimensions

def publicInputs (p : ℕ) (σ : Word) : File :=
  let a := parse p σ
  [p.bits,(ell p).bits,(a 0).val.bits,(a 1).val.bits,(a 2).val.bits,(a 3).val.bits]

theorem prepare_ok {p : ℕ} [Fact p.Prime] (hp : 2 < p) (σ : Word) (hs : σ.length = 4*ell p) :
    BitEffect prepare (inputs p σ) (atRest (publicInputs p σ)) (7400*(ell p+1)^2) := by
  let d := σ.take (ell p)
  let t := σ.drop (ell p)
  let c := t.take (ell p)
  let u := t.drop (ell p)
  let b := u.take (ell p)
  let v := u.drop (ell p)
  let a := v.take (ell p)
  have he := order_length hp
  have hd : p.bits.length = d.length := by simp only [d,List.length_take]; omega
  have hc : p.bits.length = c.length := by simp only [c,t,List.length_take,List.length_drop]; omega
  have hb : p.bits.length = b.length := by simp only [b,u,t,List.length_take,List.length_drop]; omega
  have ha : p.bits.length = a.length := by simp only [a,v,u,t,List.length_take,List.length_drop]; omega
  have hv : a++[] = v := by
    rw [List.append_nil]
    exact List.take_of_length_le (by simp only [v,u,t,List.length_drop]; omega)
  have hs' : d++(c++(b++(a++[]))) = σ := by
    rw [hv,show b++v = u from List.take_append_drop _ _,
      show c++u = t from List.take_append_drop _ _,show d++t = σ from List.take_append_drop _ _]
  have hw := ((unpack_ok p a b c d ha hb hc hd).seq
    (normalizeFields_ok (by omega : 0 < p) a b c d ha hb hc hd)).seq
    (dimensions_ok p.bits [canonical p a,canonical p b,canonical p c,canonical p d])
  rw [hs',he] at hw
  exact hw.mono (by nlinarith)

#print axioms prepare_ok
end CDHDLog.Machine.Public.Bits.Regs
