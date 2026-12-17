import ThetaParity
import ThetaCentral

/-! Frobenius-stable support on the sixteen half-periods. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b} {f : Plane → ℂ}

theorem sign_color (ha : Odd a) (l : Lat) :
    sign a l = if color (parity l) = 0 then 1 else -1 := by
  simp only [sign]
  have he : ((refinement a l : ℤ) : ZMod 2) = color (parity l) := by
    rw [refinement_parity,ha.intCast_zmod_two]; rfl
  split_ifs with h
  · rw [phase_int_congr (n:=0) (by rw [he,h,Int.cast_zero])]; simp
  · rw [phase_int_congr (n:=1) (by rw [he,Int.cast_one]; exact (color_cases _).resolve_left h),
      phase_int]; simp

theorem Rel.f_node (ha : Odd a) (hp : Odd p) (hb : Odd b) (t : T2) :
    Rel c (frob c (node c t)) (node c (rot t)) := by
  rw [node_f]
  have he := node_mid c (forward (p:ℤ) a b (lift2 t))
  rw [parity_f hp ha hb,parity_lift] at he
  exact he

theorem val_eq_iff {x y : ℂ} {r : Γ} (h : v (x-y) < r) : v x = r ↔ v y = r := by
  constructor
  · intro hx
    rw [← hx] at h
    exact (v.map_eq_of_sub_lt (by rwa [← v.map_neg (y-x),neg_sub])).trans hx
  · intro hy
    rw [← hy] at h
    exact (v.map_eq_of_sub_lt h).trans hy

def Active (c : CMRoots p a b) (v : Valuation ℂ Γ) (f : Plane → ℂ) (t : T2) :=
  v (f (node c t)) = 1

namespace Seed
variable (S : Seed c v f)
include S

theorem rotate (t : T2) : Active c v f (rot t) ↔ Active c v f t := by
  obtain ⟨r,hr,h⟩ := S.tors_frobenius
  have he := val_eq_iff (h _ (tors_node c t))
  have hu := Rel.f_node (c:=c) S.ord.ha S.ord.hp S.ord.hb t
  rw [map_mul,hr,one_mul,hu.val v S.level (tors_node c _),map_pow,
    pow_eq_one_iff_of_nonneg zero_le (Fact.out : p.Prime).ne_zero] at he
  exact he.symm

theorem active_sign {t : T2} (ht : Active c v f t) : sign a (lift2 t) = -1 := by
  have hn := v.ne_zero_iff.mp (by rw [show v (f (node c t)) = _ from ht]; exact one_ne_zero)
  have he := S.level.half_parity S.odd (lift2 t) 0
  simp only [neg_zero,shifted,move,pow_one,form_zero',phase_zero,one_mul,zero_add] at he
  have h : (1:ℂ) = -sign a (lift2 t) := mul_right_cancel₀ hn ((one_mul _).trans he)
  exact neg_eq_iff_eq_neg.mp h.symm

theorem active_color (t : T2) (ht : Active c v f t) : color t = 1 := by
  have he := S.active_sign ht
  rw [sign_color S.ord.ha,parity_lift] at he
  exact (color_cases t).resolve_left (fun h => by norm_num [h] at he)

theorem inactive_lt {t : T2} (h : ¬Active c v f t) : v (f (node c t)) < 1 :=
  lt_of_le_of_ne (S.upper t) h

#print axioms rotate
end Seed
end CDHDLog.HyperII.Series
