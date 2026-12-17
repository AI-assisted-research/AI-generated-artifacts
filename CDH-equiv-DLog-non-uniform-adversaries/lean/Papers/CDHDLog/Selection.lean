import Curves
import Ratio

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
pp. 6–7. Draft proofs for the final counting step in Proposition 7.
-/
noncomputable section
namespace CDHDLog
open Finset
variable {p : ℕ} [Fact p.Prime]

/-- At most ten scalings per ratio. Here b₀ is the nonzero constant
coefficient before scaling. -/
theorem scaling_card (b₀ : (ZMod p)ˣ) (V : Finset (ZMod p)ˣ) :
    V.card ≤ (V.image (fun u => b₀ / u^10)).card * 10 := by
  let R := V.image (fun u => b₀ / u^10)
  let fiber := fun h : (ZMod p)ˣ => univ.filter fun u : (ZMod p)ˣ => u^10 = b₀ / h
  have covers : V ⊆ R.biUnion fiber := by
    intro u hu
    apply mem_biUnion.mpr
    refine ⟨b₀ / u^10, mem_image_of_mem _ hu, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    rw [div_div_eq_mul_div, mul_comm, mul_div_cancel_right]
  calc
    _ ≤ _ := card_le_card covers
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _h ∈ R, 10 := by
      refine sum_le_sum fun h _ => ?_
      apply le_trans (card_nthRoots_subgroup_units (Units.coeHom (ZMod p))
        Units.val_injective (show 0 < 10 by decide) (b₀ / h))
      exact Polynomial.card_nthRoots _ _
    _ = _ := by simp [R]

/-- Finite form of the last exclusion. V contains scalings left after (i) and
(ii). U is any common exceptional set after undoing scaling, bounded as in
(6). The crude thresholds 1/3 and 100 suffice for all large primes. -/
theorem select_scaling (b₀ : (ZMod p)ˣ) (U V : Finset (ZMod p)ˣ) (l : ℕ)
    (hl : 1 ≤ l) (hp : 100 * (1000 * l^2)^2 < p)
    (hu : (U.card : ℝ) ≤ 3 * l * Real.sqrt p) (hv : p ≤ 3 * V.card) :
    ∃ u ∈ V, ∀ z : (ZMod p)ˣ, ∃ i : Fin (1000 * l^2),
      z * (b₀ / u^10) ^ i.val ∉ U := by
  let M := 1000 * l^2
  have hM : 2 ≤ M := by unfold M; have : 1 ≤ l^2 := Nat.one_le_pow 2 l hl; omega
  by_contra! h
  let R := V.image (fun u => b₀ / u^10)
  have incl : R ⊆ univ.filter (fun r : (ZMod p)ˣ =>
      ∃ z : (ZMod p)ˣ, ∀ i : Fin M, z * r^i.val ∈ U) := by
    intro r hr
    obtain ⟨u, hmem, rfl⟩ := mem_image.mp hr
    exact mem_filter.mpr ⟨mem_univ _, h u hmem⟩
  have hr := le_trans (Nat.cast_le (α := ℝ) |>.mpr (card_le_card incl)) (ratio_bound U M hM)
  have hlarge : (p : ℝ) ≤ 3 * ((R.card : ℝ) * 10) := by
    exact_mod_cast hv.trans (Nat.mul_le_mul_left 3 (scaling_card b₀ V))
  have hsmall : (100 : ℝ) * (M : ℝ)^2 < p := by exact_mod_cast hp
  have hM' : (M : ℝ) = 1000 * (l : ℝ)^2 := by simp [M]
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hp' : (0:ℝ) ≤ p := by positivity
  have hfrac : (U.card : ℝ)^2 / (M - 1 : ℝ) ≤ p / 100 := by
    apply (div_le_iff₀ (by rw [hM']; nlinarith : 0 < (M:ℝ) - 1)).mpr
    calc
      _ ≤ (3 * (l:ℝ) * Real.sqrt p)^2 := pow_le_pow_left₀ (by positivity) hu 2
      _ = 9 * (l:ℝ)^2 * p := by rw [mul_pow, Real.sq_sqrt hp']; ring
      _ ≤ _ := by
        rw [hM']
        have : (0:ℝ) ≤ 100 * (l:ℝ)^2 - 1 := by nlinarith
        nlinarith [mul_nonneg this hp']
  linarith

/-- Remaining inputs from pp. 6–7. The witness for each candidate verifies
the first two coordinate tests, includes the stated constant term, and
transports exceptional elements by (7). No progression or third test is
assumed. U can be the exceptional set of the unscaled polynomial. -/
def candidate (b : ℝ) (b₀ u : (ZMod p)ˣ) (U : Finset (ZMod p)ˣ) : Prop :=
  ∃ (a : Fin 4 → ZMod p) (J : Jacobian (quintic a)) (c : Fin (ell p) → ZMod p),
    let f := quintic a
    goodCurve b f J ∧ greedy f c ∧ f.eval 0 = ↑(b₀ / u^10) ∧
    f.eval 1 ≠ 0 ∧ IsSquare (f.eval 1) ∧
    (∀ y : ZMod p, y^2 = f.eval 1 → pointGenerates J 1 y) ∧
    (∃ j : Fin (ell p), ¬ IsSquare (f.eval 0 + (j.val : ZMod p))) ∧
    ∀ z : (ZMod p)ˣ, (∀ j, ¬ IsSquare (f.eval (c j * (z : ZMod p)))) → u^2 * z ∈ U

/-- All three coordinate tests from sufficiently many candidates and (6).
The conclusion uses the exact `coordinates` predicate of Proposition 7. -/
theorem finish_coordinates (b : ℝ) (b₀ : (ZMod p)ˣ) (U V : Finset (ZMod p)ˣ)
    (hl : 1 ≤ ell p) (hp : 100 * (1000 * ell p^2)^2 < p)
    (hu : (U.card : ℝ) ≤ 3 * ell p * Real.sqrt p) (hv : p ≤ 3 * V.card)
    (hc : ∀ u ∈ V, candidate b b₀ u U) :
    ∃ (a : Fin 4 → ZMod p) (J : Jacobian (quintic a)),
      goodCurve b _ J ∧ ∃ c, coordinates J c := by
  obtain ⟨u, huV, hsel⟩ := select_scaling b₀ U V (ell p) hl hp hu hv
  obtain ⟨a, J, c, hg, gc, he, hn, hs, hgen, hshift, htransport⟩ := hc u huV
  refine ⟨a, J, hg, c, gc, hn, hs, hgen, hshift, ?_⟩
  intro t ht
  let w := Units.mk0 t ht
  obtain ⟨i, hi⟩ := hsel (u^2 * w)
  by_contra! h
  apply hi
  rw [mul_assoc, mul_comm w]
  apply htransport
  intro j
  simpa [he, mul_assoc, w] using h j i

#print axioms select_scaling
#print axioms finish_coordinates
end CDHDLog
