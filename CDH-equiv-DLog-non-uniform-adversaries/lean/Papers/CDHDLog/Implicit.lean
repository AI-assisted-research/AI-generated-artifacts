import Oracle

/-! Implicit arithmetic for §5.1. The binary powering routine takes an
abstract oracle and returns the output label and number of calls. -/
noncomputable section
namespace CDHDLog.Implicit

variable {p : ℕ} [Fact p.Prime] (P : Presentation p)
local instance : Group P.G := P.group

/-- Only the oracle has access to the inverse labeling bijection. -/
def cdh (u v : P.G) := P.label (P.label.symm u * P.label.symm v)

theorem product (x y : ZMod p) : cdh P (P.label x) (P.label y) = P.label (x*y) := by
  simp [cdh]

theorem add (x y : ZMod p) : P.label x * P.label y = P.label (x + y) := by
  have hc : Nat.card P.G = p := by
    rw [← Nat.card_congr P.label, Nat.card_eq_fintype_card, ZMod.card]
  rw [P.power, P.power, P.power, ← pow_add, ZMod.val_add]
  simpa only [hc] using (pow_mod_natCard P.g (x.val + y.val)).symm

theorem neg (x : ZMod p) : (P.label x)⁻¹ = P.label (-x) := by
  apply inv_eq_of_mul_eq_one_right
  rw [add, add_neg_cancel, P.power, ZMod.val_zero, pow_zero]

omit [Fact p.Prime] in
theorem equal (x y : ZMod p) : P.label x = P.label y ↔ x = y := P.label.injective.eq_iff

/-- Binary exponentiation reads the public exponent as a little-endian bit list.
Its only access to the hidden base is through the supplied oracle. -/
def power {G : Type} (O : G → G → G) (one base : G) : List Bool → G × ℕ
  | [] => (one, 0)
  | b :: bs =>
    let (a, q) := power O one base bs
    let a' := O a a
    if b then (O base a', q+2) else (a', q+1)

theorem power_correct (x : ZMod p) (n : ℕ) :
    (power (cdh P) P.g (P.label x) n.bits).1 = P.label (x^n) ∧
    (power (cdh P) P.g (P.label x) n.bits).2 ≤ 2 * n.bits.length := by
  induction n using Nat.binaryRec' with
  | zero =>
    simp [power, P.power, ZMod.val_one]
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h]
    cases b <;> simp only [power, ih.1, product, Bool.false_eq_true, ite_false, ite_true, List.length_cons]
    all_goals constructor
    all_goals first | omega | simp [Nat.bit, two_mul, pow_add, pow_succ']

theorem inversion (x : ZMod p) (hx : x ≠ 0) :
    (power (cdh P) P.g (P.label x) (p-2).bits).1 = P.label x⁻¹ ∧
    (power (cdh P) P.g (P.label x) (p-2).bits).2 ≤ 2 * ell p := by
  have h := (Fact.out : p.Prime).one_lt
  have he : x^(p-2) = x⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, show p-2+1 = p-1 by omega, ZMod.pow_card_sub_one_eq_one hx]
  have hb : (p-2).bits.length ≤ ell p := by
    rw [Nat.size_eq_bits_len, Nat.size_le]
    exact lt_of_lt_of_le (by omega : p-2 < p) (Nat.le_pow_clog (by decide : 1 < 2) p)
  obtain ⟨hl, hc⟩ := power_correct P x (p-2)
  exact ⟨by rw [hl, he], hc.trans (Nat.mul_le_mul_left 2 hb)⟩

#print axioms inversion
end CDHDLog.Implicit
