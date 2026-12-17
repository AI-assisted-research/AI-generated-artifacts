import RootCount

/-! Distinct split quadratic factors correspond to two rational affine
points with distinct x-coordinates. The midpoint parameter is a. -/
noncomputable section
namespace CDHDLog.PointCount
open Polynomial Finset

theorem points_sum {K : Type} [Field K] [Fintype K] (f : K[X]) :
    Nat.card (Points f) = ∑ x, Nat.card (Roots (f.eval x)) := by
  let e : Points f ≃ (Σ x, Roots (f.eval x)) :=
    ⟨fun z => ⟨z.val.1,z.val.2,z.property⟩,fun z => ⟨(z.1,z.2.val),z.2.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [Nat.card_congr e,Nat.card_sigma]

variable {p : ℕ} [Fact p.Prime] (f : Pol p)

def rationalPairSum (k : ZMod p) :=
  ∑ a, Nat.card (Roots (f.eval (a+k))) * Nat.card (Roots (f.eval (a-k)))

theorem rational_square (hp : 2 < p) :
    (Nat.card (Points f))^2 = ∑ k, rationalPairSum f k := by
  let e : ZMod p × ZMod p ≃ ZMod p × ZMod p := {
    toFun := fun z => (z.2+z.1,z.2-z.1)
    invFun := fun z => ((z.1-z.2)/2,(z.1+z.2)/2)
    left_inv := by intro z; ext <;> dsimp <;> field_simp [two_ne hp] <;> ring
    right_inv := by intro z; ext <;> dsimp <;> field_simp [two_ne hp] <;> ring }
  let g := fun z : ZMod p × ZMod p =>
    Nat.card (Roots (f.eval z.1)) * Nat.card (Roots (f.eval z.2))
  have he := e.sum_comp g
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  rw [points_sum,sq,sum_mul]
  simp_rw [mul_sum]
  exact he.symm

theorem split_iff (hp : 2 < p) {k : ZMod p} (hk : k ≠ 0) (a c d : ZMod p) :
    quad a (k^2) ∣ f - lin c d ^ 2 ↔
      (c+d*(a+k))^2 = f.eval (a+k) ∧ (c+d*(a-k))^2 = f.eval (a-k) := by
  have he : quad a (k^2) = (X-C (a+k))*(X-C (a-k)) := by
    simp [quad]; ring
  have hu : IsUnit ((a+k)-(a-k)) := by
    rw [show (a+k)-(a-k)=2*k by ring]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (two_ne hp) hk)
  have hg (x y z : Pol p) (h : IsCoprime x y) : x*y ∣ z ↔ x ∣ z ∧ y ∣ z :=
    ⟨fun h => ⟨dvd_of_mul_right_dvd h,dvd_of_mul_left_dvd h⟩,fun h1 => h.mul_dvd h1.1 h1.2⟩
  rw [he,hg _ _ _ (isCoprime_X_sub_C_of_isUnit_sub hu),dvd_iff_isRoot,dvd_iff_isRoot]
  simp only [IsRoot,lin,eval_sub,eval_pow,eval_add,eval_C,eval_mul,eval_X,sub_eq_zero]
  exact and_congr eq_comm eq_comm

theorem split_count (hp : 2 < p) {k : ZMod p} (hk : k ≠ 0) :
    Nat.card (QuadPairs f (k^2)) = rationalPairSum f k := by
  let T := fun a => Roots (f.eval (a+k)) × Roots (f.eval (a-k))
  let e : QuadPairs f (k^2) ≃ Sigma T := {
    toFun := fun ⟨⟨a,c,d⟩,h⟩ =>
      ⟨a,⟨_,((split_iff f hp hk a c d).mp h).1⟩,⟨_,((split_iff f hp hk a c d).mp h).2⟩⟩
    invFun := fun ⟨a,⟨y,hy⟩,⟨w,hw⟩⟩ =>
      let d := (y-w)/(2*k)
      let c := y-d*(a+k)
      ⟨(a,c,d),(split_iff f hp hk _ _ _).mpr ⟨by simpa [c],
        by rw [show c+d*(a-k)=w by unfold c d; field_simp [two_ne hp,hk]; ring]; exact hw⟩⟩
    left_inv := by
      rintro ⟨⟨a,c,d⟩,h⟩
      apply Subtype.ext
      have he : (c+d*(a+k)-(c+d*(a-k)))/(2*k)=d := by field_simp [two_ne hp,hk]; ring
      dsimp only
      rw [he,add_sub_cancel_right]
    right_inv := by
      rintro ⟨a,⟨y,hy⟩,⟨w,hw⟩⟩
      refine Sigma.ext (by rfl) ?_
      apply heq_of_eq
      apply Prod.ext <;> apply Subtype.ext <;> dsimp only
      · ring
      · field_simp [two_ne hp,hk]; ring }
  rw [Nat.card_congr e,Nat.card_sigma]
  simp only [T,Nat.card_prod,rationalPairSum]

#print axioms split_count
end CDHDLog.PointCount
