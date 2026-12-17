import ExtensionPairs

/-! The double-root interpolation condition on a squarefree curve.
A double support point requires y ≠ 0 and fixes the slope uniquely. -/
noncomputable section
namespace CDHDLog.PointCount
open Polynomial Finset
variable {p : ℕ} [Fact p.Prime] (f : Pol p)

theorem double_iff (a : ZMod p) :
    (X-C a)^2 ∣ f ↔ f.eval a = 0 ∧ (derivative f).eval a = 0 := by
  constructor
  · rintro ⟨g,rfl⟩
    simp [sq,derivative_mul]
  · rintro ⟨h,h'⟩
    have hd : X-C a ∣ f := dvd_iff_isRoot.mpr h
    obtain ⟨g,rfl⟩ := hd
    simp [derivative_mul] at h'
    rw [sq]
    exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr h')

theorem simple (hs : Squarefree f) (a : ZMod p) (h : f.eval a = 0) :
    (derivative f).eval a ≠ 0 := by
  intro hd
  apply not_isUnit_X_sub_C a
  exact hs _ (by rw [← sq]; exact (double_iff f a).mpr ⟨h,hd⟩)

abbrev NonzeroRoots (w : ZMod p) := {y : ZMod p // y^2 = w ∧ y ≠ 0}

theorem diagonal_iff (hp : 2 < p) (hs : Squarefree f) (a c d : ZMod p) :
    quad a 0 ∣ f - lin c d ^ 2 ↔
      ((c+d*a)^2 = f.eval a ∧ c+d*a ≠ 0) ∧ (derivative f).eval a / (2*(c+d*a)) = d := by
  rw [quad,map_zero,sub_zero,double_iff,eval_sub,eval_pow,sub_eq_zero,
    map_sub,derivative_pow,eval_sub,sub_eq_zero]
  have hl : derivative (lin c d) = C d := by simp [lin]
  have he : (lin c d).eval a = c+d*a := by simp [lin]
  rw [hl,eval_mul,eval_mul,eval_pow,he,eval_C,eval_C]
  norm_num
  constructor
  · rintro ⟨hy,hd⟩
    have hn : c+d*a ≠ 0 := by
      intro hz
      exact simple f hs a (by simp [hy,hz]) (by simp [hd,hz])
    exact ⟨⟨hy.symm,hn⟩,(div_eq_iff (mul_ne_zero (two_ne hp) hn)).mpr (by rw [hd]; ring)⟩
  · rintro ⟨⟨hy,hn⟩,hd⟩
    exact ⟨hy.symm,by rw [(div_eq_iff (mul_ne_zero (two_ne hp) hn)).mp hd]; ring⟩

theorem diagonal_count (hp : 2 < p) (hs : Squarefree f) :
    Nat.card (QuadPairs f 0) = ∑ a, Nat.card (NonzeroRoots (f.eval a)) := by
  let T := fun a => NonzeroRoots (f.eval a)
  let e : QuadPairs f 0 ≃ Sigma T := {
    toFun := fun ⟨⟨a,c,d⟩,h⟩ => ⟨a,_,((diagonal_iff f hp hs a c d).mp h).1⟩
    invFun := fun ⟨a,⟨y,hy⟩⟩ =>
      let d := (derivative f).eval a / (2*y)
      ⟨(a,y-d*a,d),(diagonal_iff f hp hs _ _ _).mpr (by rw [sub_add_cancel]; exact ⟨hy,rfl⟩)⟩
    left_inv := by
      rintro ⟨⟨a,c,d⟩,h⟩
      apply Subtype.ext
      dsimp only
      rw [((diagonal_iff f hp hs a c d).mp h).2,add_sub_cancel_right]
    right_inv := by
      rintro ⟨a,⟨y,hy⟩⟩
      refine Sigma.ext (by rfl) ?_
      apply heq_of_eq
      apply Subtype.ext
      dsimp only
      rw [sub_add_cancel] }
  rw [Nat.card_congr e,Nat.card_sigma]

#print axioms diagonal_count
end CDHDLog.PointCount
