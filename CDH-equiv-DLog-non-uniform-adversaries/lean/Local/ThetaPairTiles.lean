import ThetaActive

/-! When two distinct half-periods are units, their own summands in the
fourfold relation are equal and contribute twice the original product. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b} {f : Plane → ℂ}

def pairQuad (x y : Plane) := quad x x y y

theorem pair_tile (c : CMRoots p a b) (f : Plane → ℂ) (l : Lat) (x y : Plane) :
    tile c f l (pairQuad x y) = sign a l * phase (form c (lat c l) x) *
      (f (x+y+mid c l) * f (x-y+mid c l) * f (mid c l) * f (mid c l)) := by
  rw [pairQuad,tile_def,turn_pair,diag,quad_add,zero_add,tensor_quad]; rfl

theorem Level.tile_left (h : Level c 1 f) (ho : ∀ z, f (-z) = -f z)
    (l : Lat) (hl : sign a l = -1) (y : Plane) :
    tile c f l (pairQuad (mid c l) y) = tensor f (pairQuad (mid c l) y) := by
  have he (z : Plane) : mid c l + z + mid c l = z + lat c l := by
    rw [add_comm _ z,add_assoc,mid_plus]
  have hz : form c (lat c l) (mid c l) = 0 := by rw [mid,form_half',form_self,zero_div]
  rw [pair_tile,hz,phase_zero,he,sub_eq_add_neg,he,h.period,h.period,hl,pow_one,pow_one,
    form_neg,phase_neg,ho,pairQuad,tensor_quad]
  field_simp

theorem Level.tile_right (h : Level c 1 f) (x : Plane) (l : Lat) :
    tile c f l (pairQuad x (mid c l)) = tensor f (pairQuad x (mid c l)) := by
  rw [pair_tile,add_assoc x,mid_plus,sub_add_cancel,h.period,pow_one,form_swap c (lat c l),
    phase_neg,pairQuad,tensor_quad]
  field_simp
  rw [sign_sq]; ring

theorem pair_weight (c : CMRoots p a b) (v : Valuation ℂ Γ) (f : Plane → ℂ)
    (u w : T2) (hu : Active c v f u) (hw : Active c v f w) :
    v (tensor f (pairQuad (node c u) (node c w))) = 1 := by
  unfold Active at hu hw
  simp [pairQuad,tensor_quad,hu,hw]

namespace Seed
variable (S : Seed c v f)
include S

theorem pair_small (u w t : T2) (h : ¬(Active c v f t ∧ Active c v f (u+w+t))) :
    v (tile c f (lift2 t) (pairQuad (node c u) (node c w))) < 1 := by
  have he := ((node_sum c u w).add (Rel.refl c (node c t))).trans (node_sum c (u+w) t)
  have ht := (tors_node c u).sub (tors_node c w)
  have h₁ := S.bound (ht.add (tors_node c t))
  rw [pair_tile,map_mul,map_mul,val_sign,(tors_lat c _).phase_unit v (tors_node c u),
    one_mul,one_mul,map_mul,map_mul,map_mul]
  change v (f (_+_+node c t)) * v (f (_-_+node c t)) * v (f (node c t)) * v (f (node c t)) < 1
  rw [he.val v S.level (tors_node c _)]
  have he' := (mul_le_of_le_one_left zero_le (S.upper (u+w+t))).trans h₁
  by_cases hh : Active c v f t
  · have hs := S.inactive_lt (fun hn => h ⟨hh,hn⟩)
    rw [show v (f (node c t)) = 1 from hh,mul_one,mul_one]
    exact (mul_le_of_le_one_right zero_le h₁).trans_lt hs
  · exact (mul_le_of_le_one_left zero_le
      ((mul_le_of_le_one_left zero_le he').trans (S.upper t))).trans_lt (S.inactive_lt hh)

#print axioms pair_small
end Seed
end CDHDLog.HyperII.Series
