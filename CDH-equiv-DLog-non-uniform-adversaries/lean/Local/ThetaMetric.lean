import ThetaParallelogram

/-! Quadraticity extends control from the half-periods to all torsion shifts. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b} {f : Plane → ℂ}

namespace Seed
variable (S : Seed c v f)
include S

theorem height_period (x : Plane) (l : Lat) :
    weight v c (lat c l) x * height v c f (x+lat c l) = height v c f x := by
  have he (t : T2) : weight v c (lat c l) x * sizeAt v c f (x+lat c l) (node c t) =
      sizeAt v c f x (node c t) := by
    rw [← sizeAt_add v f x (tors_lat c l) (tors_node c t),add_comm (lat c l),
      sizeAt_add v f x (tors_node c t) (tors_lat c l),S.level.size_period,sizeAt_eq]
  obtain ⟨i,hi⟩ := height_eq v c f x
  obtain ⟨j,hj⟩ := height_eq v c f (x+lat c l)
  exact le_antisymm (by rw [hj,he]; exact node_le _ _ _ _ _)
    (by rw [hi,← he]; exact mul_le_mul_right (node_le _ _ _ _ _) _)

theorem height_lat (l : Lat) : height v c f (lat c l) = 1 := by
  simpa [S.height_zero] using S.height_period 0 l

theorem height_neg (x : Plane) : height v c f (-x) = height v c f x := by
  have he (z : Plane) (u : T2) :
      sizeAt v c f (-z) (node c u) = sizeAt v c f z (node c u) := by
    change v (shifted c (lift2 u) f (-z)) = v (shifted c (lift2 u) f z)
    rw [S.level.half_parity S.odd,map_mul,v.map_neg,val_sign,one_mul]
  obtain ⟨i,hi⟩ := height_eq v c f x
  obtain ⟨j,hj⟩ := height_eq v c f (-x)
  exact le_antisymm (by rw [hj,he]; exact node_le _ _ _ _ _)
    (by rw [hi,← he]; exact node_le _ _ _ _ _)

theorem height_nsmul (hp : 3 < p) (x : Plane) (n : ℕ) :
    height v c f (n • x) = height v c f x ^ (n^2) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [S.height_zero]
  | one => simp
  | more n h₀ h₁ =>
    apply mul_right_cancel₀ (S.height_pos (n • x)).ne'
    rw [show (n+2) • x = (n+1) • x + x by rw [add_smul (n+1) 1,one_smul],
      show height v c f (n • x) = height v c f ((n+1) • x - x) by
        rw [add_smul,one_smul,add_sub_cancel_right],
      S.parallelogram hp,add_smul n 1 x,one_smul,add_sub_cancel_right,h₀]
    rw [show n • x+x = (n+1) • x by rw [add_smul,one_smul],h₁,
      ← pow_mul,← pow_add,← pow_add]
    congr 1; ring

theorem height_tors (hp : 3 < p) {t : Plane} (ht : Tors c t) : height v c f t = 1 := by
  obtain ⟨n,hn,l,hl⟩ := ht
  apply (pow_eq_one_iff_of_nonneg zero_le (pow_ne_zero 2 hn)).mp
  rw [← S.height_nsmul hp,hl,S.height_lat]

theorem height_step (hp : 3 < p) (x : Plane) {t : Plane} (ht : Tors c t) (n : ℕ) :
    height v c f (x+n • t) * (height v c f x)^n =
    (height v c f (x+t))^n * height v c f x := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h₀ h₁ =>
    have H := S.parallelogram hp (x+(n+1) • t) t
    rw [S.height_tors hp ht,one_pow,mul_one,
      show x+(n+1) • t - t = x+n • t by rw [add_smul,one_smul,← add_assoc,add_sub_cancel_right],
      show x+(n+1) • t + t = x+(n+2) • t by rw [add_smul (n+1) 1,one_smul,add_assoc]] at H
    apply mul_right_cancel₀ (mul_ne_zero (S.height_pos (x+n • t)).ne'
      (pow_ne_zero n (S.height_pos x).ne'))
    rw [mul_mul_mul_comm,H,← pow_add,show n+2+n = (n+1)*2 by omega,
      pow_mul,← mul_pow,h₁,h₀,mul_pow,← pow_mul,
      mul_mul_mul_comm (_ ^ (n+2)) (height _ _ _ x),← pow_add,sq (height v c f x)]
    rw [show n+2+n = (n+1)*2 by omega]

theorem height_translate (hp : 3 < p) (x : Plane) {t : Plane} (ht : Tors c t) :
    weight v c t x * height v c f (x+t) = height v c f x := by
  obtain ⟨n,hn,l,hl⟩ := ht
  apply (pow_left_inj₀ zero_le zero_le hn).mp
  apply mul_right_cancel₀ (S.height_pos x).ne'
  rw [mul_pow,← weight_nsmul,mul_assoc,← S.height_step hp _
    (show Tors c t from ⟨n,hn,l,hl⟩),hl,← mul_assoc,S.height_period,mul_comm]

#print axioms height_translate
end Seed
end CDHDLog.HyperII.Series
