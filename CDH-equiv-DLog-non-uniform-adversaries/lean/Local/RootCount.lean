import PairCount

/-! Quadratic parameter multiplicities. Every scalar occurs twice
among t=k² and t=D k² together, including zero. -/
noncomputable section
namespace CDHDLog.PointCount
open Finset
variable {K : Type} [Field K]

abbrev Roots (x : K) := {y : K // y^2 = x}

theorem roots_zero : Nat.card (Roots (0 : K)) = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  have he (z : Roots (0 : K)) : z.val = 0 := by simpa using z.property
  exact ⟨⟨fun z w => Subtype.ext ((he z).trans (he w).symm)⟩,⟨⟨0,by simp⟩⟩⟩

theorem roots_two (h : (2 : K) ≠ 0) {x : K} (hx : x ≠ 0) (hs : IsSquare x) :
    Nat.card (Roots x) = 2 := by
  obtain ⟨r,rfl⟩ := IsSquare.exists_sq x hs
  have hr : r ≠ 0 := by intro he; simp [he] at hx
  apply Nat.card_eq_two_iff.mpr
  refine ⟨⟨r,rfl⟩,⟨-r,neg_sq _⟩,?_,?_⟩
  · intro he
    have hh : r = -r := congrArg Subtype.val he
    apply mul_ne_zero h hr
    rw [two_mul,← eq_neg_iff_add_eq_zero]
    exact hh
  · apply Set.eq_univ_of_forall
    intro z
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp z.property with h|h
    · exact Set.mem_insert_iff.mpr (Or.inl (Subtype.ext h))
    · exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr (Subtype.ext h))

theorem roots_none {x : K} (hx : ¬IsSquare x) : Nat.card (Roots x) = 0 := by
  apply Nat.card_eq_zero.mpr
  left
  exact ⟨fun z => hx (by rw [← z.property]; exact IsSquare.sq _)⟩

variable {p : ℕ} [Fact p.Prime] {D : ZMod p}

theorem nonsquare_ne (hD : ¬IsSquare D) : D ≠ 0 :=
  fun h => hD (by rw [h]; exact IsSquare.zero)

theorem exchange (hD : ¬IsSquare D) {t : ZMod p} (ht : t ≠ 0) :
    IsSquare (t/D) ↔ ¬IsSquare t := by
  have hn := nonsquare_ne hD
  constructor
  · intro hd hs
    have h := hs.div hd
    rw [div_div_eq_mul_div,mul_comm t, mul_div_cancel_right₀ _ ht] at h
    exact hD h
  · intro hs
    have ht' := (ZMod.pow_div_two_eq_neg_one_or_one p ht).resolve_left
      (mt (ZMod.euler_criterion p ht).mpr hs)
    have hd' := (ZMod.pow_div_two_eq_neg_one_or_one p hn).resolve_left
      (mt (ZMod.euler_criterion p hn).mpr hD)
    rw [ZMod.euler_criterion p (div_ne_zero ht hn),div_pow,ht',hd',div_self (by simp)]

theorem roots_sum (hp : 2 < p) (hD : ¬IsSquare D) (t : ZMod p) :
    Nat.card (Roots t) + Nat.card (Roots (t/D)) = 2 := by
  by_cases ht : t = 0
  · rw [ht,zero_div,roots_zero]
  by_cases hs : IsSquare t
  · rw [roots_two (two_ne hp) ht hs,roots_none (mt (exchange hD ht).mp (not_not.mpr hs))]
  · rw [roots_none hs,roots_two (two_ne hp) (div_ne_zero ht (nonsquare_ne hD))
      ((exchange hD ht).mpr hs),zero_add]

theorem weighted (g A : ZMod p → ZMod p) (F : ZMod p → ℕ)
    (h : ∀ x t, g x = t ↔ x^2 = A t) :
    ∑ x, F (g x) = ∑ t, Nat.card (Roots (A t))*F t := by
  rw [← Fintype.sum_fiberwise g]
  apply sum_congr rfl
  intro t _
  have he : Nat.card {x // g x = t} = Nat.card (Roots (A t)) :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun x => h x t))
  rw [← he,Nat.card_eq_fintype_card]
  simpa only [sum_const,card_univ,smul_eq_mul] using
    sum_congr (rfl : (@univ {x // g x = t} _) = univ)
      (fun z _ => congrArg F z.property)

theorem weighted_sum (hp : 2 < p) (hD : ¬IsSquare D) (F : ZMod p → ℕ) :
    (∑ k : ZMod p, F (k^2)) + (∑ k : ZMod p, F (D*k^2)) = 2 * ∑ t, F t := by
  rw [weighted (fun k => k^2) id F (fun _ _ => Iff.rfl),
    weighted (fun k => D*k^2) (fun t => t/D) F
      (fun k t => by rw [eq_div_iff (nonsquare_ne hD),mul_comm D]),← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro t _
  rw [id,← add_mul,roots_sum hp hD]

#print axioms weighted_sum
end CDHDLog.PointCount
