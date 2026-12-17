import Diagonal

/-! Point counts over the two finite fields determine the number of
reduced pairs. The diagonal contributes an extra 2p in the doubled count. -/
noncomputable section
namespace CDHDLog.PointCount
open Polynomial Finset
variable {p : ℕ} [Fact p.Prime] (D : ZMod p) [hd : Fact (¬ IsSquare D)]

theorem square_ext (w : ZMod p) : IsSquare (base D w) := by
  by_cases hw : IsSquare w
  · exact hw.map (base D)
  obtain ⟨y,hy⟩ := IsSquare.exists_sq _ ((exchange hd.out (show w ≠ 0 by
    intro he; exact hw (by rw [he]; exact IsSquare.zero))).mpr hw)
  have he := (div_eq_iff (nonsquare_ne hd.out)).mp hy
  refine ⟨⟨0,y⟩,?_⟩
  ext <;> simp
  rw [he]
  ring

theorem fiber_diagonal (hp : 2 < p) (w : ZMod p) :
    Nat.card (Roots w) * Nat.card (Roots w) + Nat.card (Roots (base D w)) =
      2 * Nat.card (NonzeroRoots w) + 2 := by
  by_cases hw : w = 0
  · subst w
    have hz : Nat.card (NonzeroRoots (0 : ZMod p)) = 0 := by
      apply Nat.card_eq_zero.mpr
      exact Or.inl ⟨fun z => z.property.2 (by simpa using z.property.1)⟩
    rw [map_zero,roots_zero,roots_zero,hz]
  have hr : Nat.card (NonzeroRoots w) = Nat.card (Roots w) := by
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro y
    exact ⟨fun h => h.1,fun h => ⟨h,by intro hz; exact hw (by simp [← h,hz])⟩⟩
  have hn : (2 : Ext D) ≠ 0 := by
    rw [← map_ofNat (base D) 2]
    exact (_root_.map_ne_zero (base D)).mpr (two_ne hp)
  rw [hr,roots_two hn ((_root_.map_ne_zero (base D)).mpr hw) (square_ext D w)]
  by_cases hs : IsSquare w
  · rw [roots_two (two_ne hp) hw hs]
  · rw [roots_none hs]

variable (f : Pol p)

theorem diagonal_sum (hp : 2 < p) (hs : Squarefree f) :
    rationalPairSum f 0 + extensionSum D f 0 = 2*Nat.card (QuadPairs f 0) + 2*p := by
  have he := sum_congr (rfl : (univ : Finset (ZMod p)) = univ)
    (fun w _ => fiber_diagonal D hp (f.eval w))
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,ZMod.card,smul_eq_mul] at he
  rw [diagonal_count f hp hs,mul_comm 2 p]
  unfold rationalPairSum extensionSum
  have h (a : ZMod p) : (extend D f).eval ⟨a,0⟩ = base D (f.eval a) := eval_map_apply (base D) a
  simpa only [add_zero,sub_zero,h] using he

theorem affine_count (hp : 2 < p) (hs : Squarefree f) :
    (Nat.card (Points f))^2 + Nat.card (Points (extend D f)) =
      2*(∑ t, Nat.card (QuadPairs f t)) + 2*p := by
  have h (k : ZMod p) : rationalPairSum f k + extensionSum D f k =
      Nat.card (QuadPairs f (k^2)) + Nat.card (QuadPairs f (D*k^2)) +
        if k = 0 then 2*p else 0 := by
    by_cases hk : k = 0
    · simp [hk,diagonal_sum D f hp hs,two_mul]
    rw [← split_count f hp hk,← nonsplit_count D f hk,ite_eq_right hk,add_zero]
  rw [rational_square f hp,extension_sum,← sum_add_distrib]
  simp_rw [h]
  rw [sum_add_distrib,sum_add_distrib,weighted_sum hp hd.out (fun t => Nat.card (QuadPairs f t))]
  simp

/-- Each projective count for an odd-degree model adds one point at infinity. -/
theorem point_identity (hp : 2 < p) (hs : Squarefree f) :
    2 * Nat.card (Reduced f) + 2*p =
      (Nat.card (Points f) + 1)^2 + (Nat.card (Points (extend D f)) + 1) := by
  rw [card_reduced f hp]
  nlinarith only [affine_count D f hp hs]

#print axioms point_identity
end CDHDLog.PointCount
