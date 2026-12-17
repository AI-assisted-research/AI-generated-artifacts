import Character
import Greedy

/-! Apply equation (5) to coprime families of quintics and linear factors,
and to the degree-ten polynomial f(X²). -/
noncomputable section
namespace CDHDLog.Character
open Finset Polynomial
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {f : Pol p}

theorem coprime_constant (F : Pol p) (a : ZMod p) (ha : a ≠ 0) :
    IsCoprime F (C a) := by
  refine ⟨0, C a⁻¹, ?_⟩
  rw [zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ ha, map_one]

theorem sq_comp (hf : Squarefree f) (g : Pol p)
    (hg : IsCoprime (f.comp g) (derivative g)) : Squarefree (f.comp g) := by
  rw [← PerfectField.separable_iff_squarefree, separable_def, derivative_comp]
  apply hg.mul_right
  exact ((separable_def _).mp (PerfectField.separable_iff_squarefree.mpr hf)).map (compRingHom g)

theorem sq_double (hp : p ≠ 2) (hf : Squarefree f) (h0 : f.eval 0 ≠ 0) :
    Squarefree (f.comp (X^2)) := by
  refine sq_comp hf _ ?_
  rw [derivative_X_pow]
  apply IsCoprime.mul_right
  · have hlt : 2 < p := by have := (Fact.out : p.Prime).two_le; omega
    exact coprime_constant _ _ (by
      intro h
      have := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at this
      contradiction)
  · change IsCoprime _ (X ^ 1)
    rw [pow_one, isCoprime_iff_aeval_ne_zero_of_isAlgClosed (ZMod p) (AlgebraicClosure (ZMod p))]
    intro r
    rw [aeval_X]
    by_cases h : r = 0
    · left
      rw [h, aeval_def, eval₂_at_zero, coeff_zero_eq_eval_zero, eval_comp]
      simpa using h0
    · exact Or.inr h

/-- Equation (6), before replacing p / 2^ℓ by 1. -/
theorem misses_bound (hw : Weil) (hp : p ≠ 2) (hf : Squarefree f)
    (hdeg : f.natDegree = 5) {c : Fin (ell p) → ZMod p} (hc : greedy f c) :
    ((misses f c).card : ℝ) ≤ p / (2:ℝ)^ell p + 5 * ell p * Real.sqrt p / 2 := by
  let F := fun j => f.comp (C (c j) * X)
  have hD (j) : (F j).natDegree = 5 := by
    rw [show F j = f.comp (C (c j) * X) from rfl, natDegree_comp,
      natDegree_C_mul_of_isUnit (IsUnit.mk0 _ (hc j).1.1), hdeg, natDegree_X, mul_one]
  have hS (j) : Squarefree (F j) := by
    exact sq_comp hf _ (by rw [derivative_C_mul_X]; exact coprime_constant _ _ (hc j).1.1)
  have hC : Pairwise fun i j => IsCoprime (F i) (F j) := by
    intro i j h
    rcases lt_or_gt_of_ne h with h | h
    · exact (hc j).1.2 i h
    · exact ((hc i).1.2 j h).symm
  let V := (misses f c).image (Units.val : (ZMod p)ˣ → ZMod p)
  have he (z) (hz : z ∈ V) (i : Fin (ell p)) (_ : i ∈ univ) :
      chi ((F i).eval z) = -1 := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    exact chi_nonsquare (by simpa [F,eval_comp] using (mem_filter.mp hu).2 i)
  simpa only [V, card_image_of_injective _ Units.val_injective, card_univ, Fintype.card_fin,
    Nat.cast_ofNat] using sieve hw hp F 5 (by decide) hD hS hC (-1) (by norm_num) univ V he

/-- Nonzero squares at every offset, excluding the cases where h+j=0. -/
def positives (p : ℕ) [Fact p.Prime] :=
  univ.filter (fun h : ZMod p => ∀ j : Fin (ell p), chi (h + (j.val : ZMod p)) = 1)

theorem positives_bound (hw : Weil) (hp : p ≠ 2) (hl : ell p < p) :
    ((positives p).card : ℝ) ≤ p / (2:ℝ)^ell p + ell p * Real.sqrt p / 2 := by
  let F := fun j : Fin (ell p) => (X + C (j.val : ZMod p))
  have hC : Pairwise fun i j => IsCoprime (F i) (F j) := by
    intro i j hij
    rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed (ZMod p) (AlgebraicClosure (ZMod p))]
    intro x
    simp only [F, map_add, aeval_X, aeval_C]
    by_contra! h
    have e := (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
      (add_left_cancel (h.1.trans h.2.symm))
    have ev := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt (i.isLt.trans hl), ZMod.val_natCast_of_lt (j.isLt.trans hl)] at ev
    exact hij (Fin.ext ev)
  have he (z) (hz : z ∈ positives p) (i : Fin (ell p)) (_ : i ∈ univ) :
      chi ((F i).eval z) = 1 := by simpa [F] using (mem_filter.mp hz).2 i
  simpa using sieve hw hp F 1 le_rfl (fun _ => natDegree_X_add_C _)
    (fun _ => (separable_X_add_C _).squarefree) hC 1 (by norm_num) univ (positives p) he

def rootsAbove (f : Pol p) :=
  univ.filter (fun u : ZMod p => IsSquare (f.eval (u^2)))

theorem roots_bound (hw : Weil) (hp : p ≠ 2) (hf : Squarefree f)
    (hdeg : f.natDegree = 5) (h0 : ∀ x : ZMod p, f.eval x ≠ 0) :
    (p : ℝ) - 9 * Real.sqrt p ≤ 2 * (rootsAbove f).card := by
  have he : (f.comp (X^2)).natDegree = 10 := by rw [natDegree_comp,hdeg]; simp
  have h := hw p hp _ (sq_double hp hf (h0 0)) (by omega)
  rw [he] at h
  have hx (x : ZMod p) : chi ((f.comp (X^2)).eval x) =
      2 * (if IsSquare (f.eval (x^2)) then (1:ℝ) else 0) - 1 := by
    rw [eval_comp, eval_pow, eval_X]
    by_cases hs : IsSquare (f.eval (x^2))
    · rw [chi_square (h0 _) hs, ite_eq_left hs]; norm_num
    · rw [chi_nonsquare hs, ite_eq_right hs]; norm_num
  have hlo := (abs_le.mp h).1
  simp_rw [hx] at hlo
  rw [sum_sub_distrib, ← mul_sum, sum_boole (fun x : ZMod p => IsSquare (f.eval (x^2))),
    sum_const, card_univ, ZMod.card, nsmul_eq_mul] at hlo
  unfold rootsAbove
  norm_num at hlo
  linarith

#print axioms roots_bound
#print axioms misses_bound
#print axioms positives_bound
end CDHDLog.Character
