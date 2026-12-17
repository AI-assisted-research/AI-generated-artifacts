import Access

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5. A bounded register loop. The head word is consumed most significant
bit first. The invariant is indexed by the number of unconsumed digits.
-/
noncomputable section
namespace CDHDLog.Machine.Public.Bits.Regs

def fold (body : Bool → Fragment) :=
  branch 3 id fun taggedBit =>
    if taggedBit then branch 3 (fun _ => false) body else pass 0

theorem fold_ok {α : Type} (R : α → File) (f : α → Bool → α)
    (ok : ℕ → α → Prop) {body : Bool → Fragment} {C : ℕ}
    (iteration : ∀ (v : Bool) (x : α) (tail : Word), ok (tail.length+1) x →
      ok tail.length (f x v) ∧
      BitEffect (body v) (atRest (tail :: R x)) (atRest (tail :: R (f x v))) C)
    (xs : Word) (x : α) (h : ok xs.length x) :
    BitEffect (fold body) (atRest (xs.reverse :: R x)) (atRest (R (xs.foldl f x)))
      (xs.length * (C+2)+3) := by
  induction xs generalizing x with
  | nil =>
    simp only [List.length_nil,zero_mul,zero_add,List.foldl_nil,List.reverse_nil]
    apply exit (bit := false) (tail := encode (R x)) (t := 2) rfl rfl
    unfold atRest
    rw [set3]
    exact pass_ok _ _
  | cons v xs ih =>
    obtain ⟨hok,he⟩ := iteration v x xs.reverse (by rwa [List.length_reverse])
    rw [List.length_reverse] at hok
    have top (r : File) :
        encode ((v::xs).reverse::r) = true :: v :: encode (xs.reverse::r) := by
      simp [encode,store,tagged]
    rw [List.foldl_cons,List.length_cons,Nat.succ_mul,show xs.length*(C+2)+(C+2)+3 =
      1+((1+C)+(xs.length*(C+2)+3)) by omega]
    apply repeat_step (bit := true) (tail := v::encode (xs.reverse::R x))
      (t := 1+C) (top (R x)) rfl _ (ih _ hok)
    unfold atRest
    rw [set3]
    simp only [ite_true]
    apply exit (bit := v) (tail := encode (xs.reverse::R x)) (t := C) rfl rfl
    rw [set3]
    exact he

theorem binary_fold (m : ℕ) :
    m.bits.reverse.foldl (fun j b => Nat.bit b j) 0 = m := by
  induction m using Nat.binaryRec' with
  | zero => rfl
  | bit a n hn ih =>
    rw [Nat.bits_append_bit n a hn,List.reverse_cons,List.foldl_append,ih]
    rfl

#print axioms fold_ok
end CDHDLog.Machine.Public.Bits.Regs
