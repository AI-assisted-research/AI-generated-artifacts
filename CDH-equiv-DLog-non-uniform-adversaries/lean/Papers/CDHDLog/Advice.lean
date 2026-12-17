import Projection
import Bridge

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5. Four-field-element advice and semantic recovery for large primes.
This does not assert a machine cost bound or that an implicit square-root
routine, a greedy search or the Jacobian operations have been compiled.
-/
noncomputable section
namespace CDHDLog
open Circuits Filter
variable {p : ℕ} [Fact p.Prime]

def fieldWord (x : ZMod p) : Bits :=
  x.val.bits ++ List.replicate (ell p - x.val.bits.length) false

theorem word_length (x : ZMod p) : (fieldWord x).length = ell p := by
  have h : x.val.bits.length ≤ ell p := by
    rw [Nat.size_eq_bits_len, Nat.size_le]
    exact lt_of_lt_of_le (ZMod.val_lt x) (Nat.le_pow_clog (by decide : 1 < 2) p)
  simp [fieldWord,Nat.add_sub_of_le h]

private theorem pad_zero (n : ℕ) : decode (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change Nat.bit false (decode _) = 0
    rw [ih]
    rfl

theorem field_decode (x : ZMod p) : (decode (fieldWord x) : ZMod p) = x := by
  unfold fieldWord decode
  rw [List.foldr_append]
  change ((x.val.bits.foldr Nat.bit (decode (List.replicate _ false)) : ℕ) : ZMod p) = x
  rw [pad_zero]
  change (decode x.val.bits : ZMod p) = x
  rw [decode_bits, ZMod.natCast_zmod_val]

/-- Words appear in descending coefficient order, each little-endian. -/
def advice (a : Fin 4 → ZMod p) : Bits :=
  fieldWord (a 3) ++ (fieldWord (a 2) ++ (fieldWord (a 1) ++ (fieldWord (a 0) ++ [])))

theorem advice_length (a : Fin 4 → ZMod p) : (advice a).length = 4 * ell p := by
  simp [advice,word_length]
  omega

def parse (p : ℕ) (s : Bits) : Fin 4 → ZMod p :=
  let read := fun w : Bits => (decode (w.take (ell p)) : ZMod p)
  let rest := fun w : Bits => w.drop (ell p)
  ![read (rest (rest (rest s))), read (rest (rest s)), read (rest s), read s]

theorem parse_advice (a : Fin 4 → ZMod p) : parse p (advice a) = a := by
  funext i
  fin_cases i <;>
    simp only [parse, advice, List.take_left' (word_length _), List.drop_left' (word_length _),
      field_decode] <;> rfl

/-- The greedy rule forces the same list from the decoded polynomial. -/
theorem greedy_unique {f : Pol p} {c d : Fin (ell p) → ZMod p}
    (hc : greedy f c) (hd : greedy f d) : c = d := by
  funext j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have ha (r : ZMod p) : available f c j r ↔ available f d j r := by
      constructor
      · rintro ⟨hr,he⟩
        exact ⟨hr,fun i hi => by rw [← ih i hi]; exact he i hi⟩
      · rintro ⟨hr,he⟩
        exact ⟨hr,fun i hi => by rw [ih i hi]; exact he i hi⟩
    exact ZMod.val_injective p (le_antisymm
      ((hc j).2 _ ((ha _).mpr (hd j).1)) ((hd j).2 _ ((ha _).mp (hc j).1)))

/-- The four words suffice to specify a valid model for the algebraic
algorithm. J witnesses the reduced-pair law and c the deterministic greedy
list. Neither appears in the transmitted string. -/
theorem semantic_recovery (h7 : Proposition7) {b : ℝ} (hb : 0 < b) (ha : abundance b) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∃ σ : Bits, σ.length = 4 * ell p ∧
      let f := quintic (parse p σ)
      ∃ (J : Jacobian f) (c : Fin (ell p) → ZMod p),
        goodCurve b f J ∧ (∀ d, greedy f d → d = c) ∧
        ∃ hc : coordinates J c, ∀ root : ZMod p → ZMod p,
          ∀ hr : ∀ z, IsSquare z → (root z)^2 = z, ∀ x : ZMod p,
            recover J (affine f 1 (root (f.eval 1)) (hr _ hc.2.2.1)) c root x = x := by
  filter_upwards [h7 b hb ha] with p hp
  intro inst
  obtain ⟨a,J,hg,c,hc⟩ := hp
  refine ⟨advice a, advice_length a, ?_⟩
  rw [parse_advice]
  exact ⟨J,c,hg,fun _ hd => greedy_unique hd hc.1,hc,recover_correct J hg c hc⟩

#print axioms parse_advice
#print axioms greedy_unique
#print axioms semantic_recovery
end CDHDLog
