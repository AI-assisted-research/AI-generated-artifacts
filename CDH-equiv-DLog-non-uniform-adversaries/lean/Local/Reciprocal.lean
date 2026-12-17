import PointTransfer

/-! A rational branch point on a sextic gives an odd-degree model.
Translate it to zero and invert the coordinate. -/
noncomputable section
namespace CDHDLog.PointCount
open Polynomial
variable {p : ℕ} [Fact p.Prime] {f : Pol p}

theorem reverse_size (h : f.coeff 0 ≠ 0) : f.reverse.natDegree = f.natDegree := by
  rw [reverse_natDegree,natTrailingDegree_eq_zero.mpr (.inr h),Nat.sub_zero]

theorem reverse_twice (h : f.coeff 0 ≠ 0) : f.reverse.reverse = f := by
  change reflect f.reverse.natDegree f.reverse = f
  rw [reverse_size h]
  exact reflect_reflect

theorem reverse_simple (h : f.coeff 0 ≠ 0) (hs : Squarefree f) :
    Squarefree f.reverse := by
  intro r hr
  obtain ⟨g,hg⟩ := hr
  have hr₀ : r.coeff 0 ≠ 0 := by
    intro hz
    have hh := congrArg (fun q : Pol p => q.coeff 0) hg
    simp [coeff_zero_reverse,hz] at hh
    simp [hh] at h
  have ht := congrArg Polynomial.reverse hg
  rw [reverse_twice h,reverse_mul_of_domain,reverse_mul_of_domain] at ht
  have hu := hs _ ⟨_,ht⟩
  have he := eq_C_coeff_zero_iff_natDegree_eq_zero.mpr
    ((reverse_size hr₀).symm.trans (natDegree_eq_zero_of_isUnit hu))
  exact he.symm ▸ (isUnit_iff_ne_zero.mpr hr₀).map C

theorem quintic_of_zero (h : f.eval 0 = 0) (hs : Squarefree f) (hf : f.natDegree = 6) :
    f.reverse.natDegree = 5 ∧ Squarefree f.reverse := by
  obtain ⟨g,rfl⟩ := X_dvd_iff.mpr (show f.coeff 0 = 0 by rw [coeff_zero_eq_eval_zero,h])
  have hg : g.coeff 0 ≠ 0 := by
    intro hz
    have h₁ := hs X (mul_dvd_mul_left _ (X_dvd_iff.mpr hz))
    simpa using natDegree_eq_zero_of_isUnit h₁
  have hn : g ≠ 0 := by intro he; simp [he] at hg
  rw [natDegree_mul X_ne_zero hn,natDegree_X] at hf
  rw [reverse_X_mul,reverse_size hg]
  exact ⟨by omega,reverse_simple hg (hs.squarefree_of_dvd (dvd_mul_left ..))⟩

def projective {K : Type} [Field K] (g : K[X]) :=
  Nat.card (Points g) + Nat.card (Roots (g.coeff 6))

theorem even_fiber (hp : 2 < p) {w : ZMod p} (hw : w ≠ 0) :
    Even (Nat.card (Roots w)) := by
  by_cases hs : IsSquare w
  · rw [roots_two (two_ne hp) hw hs]; decide
  · rw [roots_none hs]; decide

/-- The nonzero fibers and the sextic fiber at infinity have even size.
Odd cardinality therefore forces a rational Weierstrass point. -/
theorem branch (hp : 2 < p) (hf : f.natDegree = 6) (ho : Odd (projective f)) :
    ∃ a : ZMod p, f.eval a = 0 := by
  by_contra! h
  apply Nat.not_even_iff_odd.mpr ho
  rw [projective,points_sum]
  have hn : f ≠ 0 := by intro e; simp [e] at hf
  exact (Finset.even_sum _ (fun x _ => even_fiber hp (h x))).add
    (even_fiber hp (by rw [← hf]; exact leadingCoeff_ne_zero.mpr hn))

#print axioms quintic_of_zero
#print axioms branch
end CDHDLog.PointCount
