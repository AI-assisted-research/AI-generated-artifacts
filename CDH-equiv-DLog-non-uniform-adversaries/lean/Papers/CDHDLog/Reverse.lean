import Oracle

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
Theorem 1 (reverse direction). Draft implementation for the machine in Oracle.
-/
noncomputable section
namespace CDHDLog.Machine

/-- Query the first input, reverse its little-endian bit stack, then
square-and-multiply the second input left-to-right. Address 9 is the loop,
with the base on the auxiliary stack and the accumulator on the main stack. -/
def reverseCode : Program :=
  [.query 1, .read 2 4 2 3, .put 3 false 1, .put 3 true 1,
   .copy 5, .save 6, .copy 7, .invert 8, .multiply 9,
   .read 3 18 10 12, .copy 11, .multiply 9,
   .copy 13, .multiply 14, .restore 15, .copy 16, .save 17, .multiply 9, .halt]

variable {p : ℕ} (P : Presentation p)
local instance : Group P.G := P.group

private def tabs {p : ℕ} (xs ys : List Bool) (i : Tape) :=
  if i = 3 then ys else if i = 2 then xs else inputs p [] i

private theorem update2 (xs ys zs : List Bool) :
    Function.update (tabs (p := p) xs ys) (2 : Tape) zs = tabs (p := p) zs ys := by
  funext i
  fin_cases i <;> rfl

private theorem update3 (xs ys zs : List Bool) :
    Function.update (tabs (p := p) xs ys) (3 : Tape) zs = tabs (p := p) xs zs := by
  funext i
  fin_cases i <;> rfl

private def load (x : P.G) (xs ys : List Bool) : State P.G :=
  {pc := 1, bits := tabs (p := p) xs ys, main := [x, P.g], queries := 1}

private def loop (x : P.G) (ys : List Bool) (n : ℕ) : State P.G :=
  {pc := 9, bits := tabs (p := p) [] ys, main := [x^n, P.g], aux := [x], queries := 1}

private def reaches (s t : State P.G) (k : ℕ) : Prop :=
  ∃ n ≤ k, run P .reverse reverseCode s n = some t

private theorem chain {s t u : State P.G} {k l : ℕ}
    (h : reaches P s t k) (h' : reaches P t u l) : reaches P s u (k + l) := by
  obtain ⟨i, hi, he⟩ := h
  obtain ⟨j, hj, hf⟩ := h'
  refine ⟨j+i, by omega, ?_⟩
  unfold run at *
  rw [Function.iterate_add_apply, he, hf]

private theorem reverseStep (x : P.G) (b : Bool) (xs ys : List Bool) :
    reaches P (load P x (b::xs) ys) (load P x xs (b::ys)) 2 := by
  refine ⟨2, le_rfl, ?_⟩
  have he : run P .reverse reverseCode (load P x (b::xs) ys) 2 =
      some { load P x xs (b::ys) with bits := Function.update (Function.update (tabs (p := p) (b::xs) ys) 2 xs) 3 (b::ys) } := by
    cases b <;> rfl
  rw [he, update2, update3]
  rfl

private theorem setup (x : P.G) (xs ys : List Bool) :
    reaches P (load P x xs ys) (loop P x (xs.reverse ++ ys) 0) (2 * xs.length + 6) := by
  induction xs generalizing ys with
  | nil =>
    refine ⟨6, le_rfl, ?_⟩
    have he : run P .reverse reverseCode (load P x [] ys) 6 =
        some {loop P x ys 0 with main := [x⁻¹ * x, P.g]} := by rfl
    rw [he, inv_mul_cancel]
    simp [loop]
  | cons b xs ih =>
    simpa [List.reverse_cons, show 2 * (xs.length + 1) + 6 =
      2 + (2 * xs.length + 6) by omega] using chain P (reverseStep P x b xs ys) (ih (b::ys))

private theorem bitStep (x : P.G) (b : Bool) (ys : List Bool) (n : ℕ) :
    reaches P (loop P x (b::ys) n) (loop P x ys (Nat.bit b n)) 7 := by
  cases b
  · refine ⟨3, by decide, ?_⟩
    have he : run P .reverse reverseCode (loop P x (false::ys) n) 3 =
        some { loop P x ys n with bits := Function.update (tabs (p := p) [] (false::ys)) 3 ys, main := [x^n * x^n, P.g] } := by rfl
    rw [he, update3, ← pow_add]
    simp [loop, Nat.bit, two_mul]
  · refine ⟨7, le_rfl, ?_⟩
    have he : run P .reverse reverseCode (loop P x (true::ys) n) 7 =
        some { loop P x ys n with bits := Function.update (tabs (p := p) [] (true::ys)) 3 ys, main := [x * (x^n * x^n), P.g] } := by rfl
    rw [he, update3, ← pow_add, ← pow_succ']
    simp [loop, Nat.bit, two_mul]

private theorem exponentiate (x : P.G) (ys : List Bool) (n : ℕ) :
    reaches P (loop P x (n.bits.reverse ++ ys) 0) (loop P x ys n) (7 * n.bits.length) := by
  induction n using Nat.binaryRec' generalizing ys with
  | zero => exact ⟨0, Nat.zero_le _, rfl⟩
  | bit b n h ih =>
    simpa [Nat.bits_append_bit n b h, List.reverse_cons, mul_add] using
      chain P (ih (b::ys)) (bitStep P x b ys n)

private theorem beginRun [Fact p.Prime] (a b : ZMod p) :
    reaches P {bits := inputs p [], main := [P.label a, P.label b, P.g]}
      (load P (P.label b) a.val.bits []) 1 := by
  refine ⟨1, le_rfl, ?_⟩
  have he : run P .reverse reverseCode
      {bits := inputs p [], main := [P.label a, P.label b, P.g]} 1 =
      some { load P (P.label b) a.val.bits [] with
        bits := Function.update (inputs p []) 2 (P.label.symm (P.label a)).val.bits } := by rfl
  have ht : Function.update (inputs p []) 2 a.val.bits = tabs (p := p) a.val.bits [] := by
    funext i
    fin_cases i <;> rfl
  rw [he, Equiv.symm_apply_apply, ht]
  rfl

private theorem product [Fact p.Prime] (a b : ZMod p) :
    (P.label b)^a.val = P.label (a*b) := by
  have hc : Nat.card P.G = p := by
    rw [← Nat.card_congr P.label, Nat.card_eq_fintype_card, ZMod.card]
  rw [P.power, P.power, ← pow_mul, mul_comm b.val, ZMod.val_mul]
  simpa only [hc] using (pow_mod_natCard P.g (a.val * b.val)).symm

/-- At most nine steps per exponent bit and eight fixed steps, including
the query. The machine may spend the unused steps at its halt instruction. -/
theorem solves_reverse [Fact p.Prime] (a b : ZMod p) :
    solvesCDH P reverseCode a b (9 * ell p + 8) := by
  let x := P.label b
  let t := {loop P x [] a.val with pc := 18}
  have e : reaches P (loop P x [] a.val) t 1 := ⟨1, le_rfl, rfl⟩
  have e' : reaches P (loop P x a.val.bits.reverse 0) (loop P x [] a.val)
      (7 * a.val.bits.length) := by simpa using exponentiate P x [] a.val
  have s : reaches P (load P x a.val.bits []) (loop P x a.val.bits.reverse 0)
      (2 * a.val.bits.length + 6) := by simpa using setup P x a.val.bits []
  obtain ⟨i, hi, he⟩ := chain P (chain P (chain P (beginRun P a b) s) e') e
  have hb : a.val.bits.length ≤ ell p := by
    rw [Nat.size_eq_bits_len, Nat.size_le]
    exact lt_of_lt_of_le (ZMod.val_lt a) (Nat.le_pow_clog (by decide : 1 < 2) p)
  refine ⟨t, ?_, rfl, rfl, ?_⟩
  · have hpad : ∀ j, run P .reverse reverseCode t j = some t := by
      intro j
      unfold run
      exact Function.iterate_fixed (by rfl) j
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show i ≤ 9 * ell p + 8 by omega)
    rw [hj, add_comm i]
    unfold run at *
    rw [Function.iterate_add_apply, he, hpad]
  · exact congrArg some (product P a b)

/-- Reverse half of Theorem 1 with a fixed 19-instruction program. -/
theorem reverse : Reverse := by
  refine ⟨reverseCode, Polynomial.C 9 * Polynomial.X + Polynomial.C 8, ?_⟩
  intro p hp P a b
  have : Fact p.Prime := ⟨hp⟩
  simpa using solves_reverse P a b

#print axioms reverse
end CDHDLog.Machine
