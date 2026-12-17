import Mathlib

/-!
CDH–DLog, uploaded PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d.
Lemma 6, p. 6. Draft proof for the multiplicative group of the prime field.
-/
namespace CDHDLog
open Finset

/-- Count ratios admitting a geometric progression of length M in U.
Repeated terms are allowed. A progression contributes M-1 distinct consecutive
ordered pairs unless the order of its ratio is below M. -/
theorem ratio_bound {p : ℕ} [Fact p.Prime] (U : Finset (ZMod p)ˣ) (M : ℕ) (hM : 2 ≤ M) :
    ((univ.filter fun h : (ZMod p)ˣ => ∃ z : (ZMod p)ˣ, ∀ i : Fin M, z * h ^ i.val ∈ U).card : ℝ)
      ≤ (M:ℝ)^2 + (U.card : ℝ)^2 / (M - 1 : ℝ) := by
  let s := univ.filter fun h : (ZMod p)ˣ => ∃ z : (ZMod p)ˣ, ∀ i : Fin M, z * h ^ i.val ∈ U
  let low := (range M).biUnion fun i => univ.filter fun h : (ZMod p)ˣ => h ^ (i+1) = 1
  have hlow : low.card ≤ M ^ 2 := by
    refine le_trans card_biUnion_le ?_
    calc
      _ ≤ ∑ _i ∈ range M, M := by
        refine sum_le_sum fun i hi => ?_
        apply le_trans (card_nthRoots_subgroup_units (Units.coeHom (ZMod p))
          Units.val_injective (Nat.succ_pos i) 1)
        exact (Polynomial.card_nthRoots _ _).trans (mem_range.mp hi)
      _ = M ^ 2 := by simp [sq]
  let high := s \ low
  have hhigh (h) (hh : h ∈ high) : M ≤ orderOf h := by
    by_contra! hsmall
    have hp := orderOf_pos h
    apply (mem_sdiff.mp hh).2
    exact mem_biUnion.mpr ⟨orderOf h - 1, mem_range.mpr (by omega),
      mem_filter.mpr ⟨mem_univ _, by rw [Nat.sub_add_cancel hp, pow_orderOf_eq_one]⟩⟩
  have hmem (h) (hh : h ∈ high) : ∃ z : (ZMod p)ˣ, ∀ i : Fin M, z * h ^ i.val ∈ U :=
    (mem_filter.mp (mem_sdiff.mp hh).1).2
  choose! z hz using hmem
  let pair := fun t : (ZMod p)ˣ × ℕ => (z t.1 * t.1 ^ t.2, z t.1 * t.1 ^ t.2 * t.1)
  have pairs : high.card * (M-1) ≤ U.card ^ 2 := by
    rw [sq, ← card_product, ← card_range (M-1), ← card_product]
    apply card_le_card_of_injOn pair
    · rintro ⟨h,i⟩ hi
      obtain ⟨hh, hi⟩ := mem_product.mp hi
      change i ∈ range (M-1) at hi
      have hi' := mem_range.mp hi
      apply mem_product.mpr
      refine ⟨hz h hh ⟨i, by omega⟩, ?_⟩
      change z h * h ^ i * h ∈ U
      rw [mul_assoc, ← pow_succ]
      exact hz h hh ⟨i+1, by omega⟩
    · rintro ⟨h,i⟩ hi ⟨g,j⟩ hj eq
      obtain ⟨hh, hi⟩ := mem_product.mp hi
      obtain ⟨_, hj⟩ := mem_product.mp hj
      change i ∈ range (M-1) at hi
      change j ∈ range (M-1) at hj
      have hi' := mem_range.mp hi
      have hj' := mem_range.mp hj
      obtain ⟨e, e'⟩ := Prod.mk.inj eq
      change z h * h ^ i = z g * g ^ j at e
      change z h * h ^ i * h = z g * g ^ j * g at e'
      rw [e] at e'
      have hg := mul_left_cancel e'
      subst g
      have ho := hhigh h hh
      have hij : i = j := pow_injOn_Iio_orderOf (show i < orderOf h by omega)
        (show j < orderOf h by omega) (mul_left_cancel e)
      rw [hij]
  have hsum : s.card ≤ M ^ 2 + high.card := by
    have hu : s ⊆ low ∪ high := by
      intro h hh
      by_cases hl : h ∈ low
      · exact mem_union_left _ hl
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hh, hl⟩)
    exact (card_le_card hu).trans ((card_union_le _ _).trans (Nat.add_le_add_right hlow _))
  have hpos : (0:ℝ) < M - 1 := by apply sub_pos.mpr; exact_mod_cast (show 1 < M from hM)
  have hprod : (high.card:ℝ) * (M - 1 : ℝ) ≤ (U.card:ℝ) ^ 2 := by
    convert (Nat.cast_le (α := ℝ)).mpr pairs using 1 <;> simp [Nat.cast_sub (show 1 ≤ M by omega)]
  change (s.card:ℝ) ≤ _
  exact le_trans (show (s.card:ℝ) ≤ (M:ℝ)^2 + high.card by exact_mod_cast hsum)
    (add_le_add_right ((le_div_iff₀ hpos).mpr hprod) _)

#print axioms ratio_bound
end CDHDLog
