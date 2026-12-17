import ThetaBalance

/-! The maximum satisfies the exact multiplicative parallelogram law.
The reverse inequality uses two complementary theta constants. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation ℂ Γ)
    {p : ℕ} [Fact p.Prime] {a b : ℤ} (c : CMRoots p a b) (f : Plane → ℂ)

def mass (X T : Quad) := v (phase (quadForm c T X)) * v (tensor f (X+T))
def heights (X : Quad) := height v c f X.1.1 * height v c f X.1.2 *
  height v c f X.2.1 * height v c f X.2.2

theorem mass_eq (X T : Quad) :
    mass v c f X T =
    sizeAt v c f X.1.1 T.1.1 * sizeAt v c f X.1.2 T.1.2 *
    sizeAt v c f X.2.1 T.2.1 * sizeAt v c f X.2.2 T.2.2 := by
  simp only [mass,quadForm,tensor,v.map_mul,phase_add,sizeAt_eq,weight,Prod.fst_add,Prod.snd_add]
  ac_rfl

theorem mass_tile (X T : Quad) (ht : Tors c T.1.1) (l : Lat) :
    v (phase (quadForm c T X)) * v (tile c f l (X+T)) =
    mass v c f (turn X) (turn T+diag (mid c l)) := by
  rw [mass,diag_translate,phase_add,tile_def,turn_add,add_assoc,
    Prod.fst_add,Prod.fst_add,form_add',phase_add]
  simp only [map_mul,val_sign,(tors_lat c l).phase_unit v ht,one_mul,mul_assoc]

variable {v c f}
namespace Seed
variable (S : Seed c v f)
include S

theorem mass_le (X T : Quad) (ht : halves c T) : mass v c f X T ≤ heights v c f X := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ht
  rw [mass_eq,heights]
  exact mul_le_mul
    (mul_le_mul (mul_le_mul (S.level.half_le v _ h₁) (S.level.half_le v _ h₂)
      zero_le zero_le) (S.level.half_le v _ h₃) zero_le zero_le)
    (S.level.half_le v _ h₄) zero_le zero_le

theorem balance_le (X : Quad) {i j k l : T2} (he : i+j+k+l = 0) :
    mass v c f X (nodes c i j k l) ≤ heights v c f (turn X) := by
  let T := nodes c i j k l
  obtain ⟨u,hu⟩ := S.largest (X+T)
  have hh := mul_le_mul_right hu (v (phase (quadForm c T X)))
  rw [mass_tile _ _ _ _ _ (tors_node c i)] at hh
  refine hh.trans (S.mass_le _ _ ?_)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := balance c he
  have ht := killed_node c u
  exact ⟨h₁.add ht,h₂.add ht,h₃.add ht,h₄.add ht⟩

theorem height_upper (x y : Plane) :
    height v c f x ^ 2 * height v c f y ^ 2 ≤ height v c f (x+y) * height v c f (x-y) := by
  obtain ⟨i,hi⟩ := height_eq v c f x
  obtain ⟨j,hj⟩ := height_eq v c f y
  have he : i+i+j+j = 0 := by rw [CharTwo.add_self_eq_zero,zero_add,CharTwo.add_self_eq_zero]
  have h := S.balance_le (quad x x y y) he
  rw [mass_eq,turn_pair] at h
  simp only [nodes,heights,quad,S.height_zero,mul_one] at h
  rw [hi,hj,sq,sq,← mul_assoc]; exact h

theorem height_lower (hp : 3 < p) (x y : Plane) :
    height v c f (x+y) * height v c f (x-y) ≤ height v c f x ^ 2 * height v c f y ^ 2 := by
  obtain ⟨i,hi⟩ := height_eq v c f (x+y)
  obtain ⟨j,hj⟩ := height_eq v c f (x-y)
  obtain ⟨k,hk,hl⟩ := even_cover (i+j)
  have hk' : v (f (node c k)) = 1 := (S.support hp _).mpr hk
  have hl' : v (f (node c (i+j+k))) = 1 := (S.support hp _).mpr hl
  have he : i+j+k+(i+j+k) = 0 := CharTwo.add_self_eq_zero _
  have h := S.balance_le (turn (quad x x y y)) he
  rw [turn_invol,turn_pair,mass_eq] at h
  simp only [nodes,heights,quad,sizeAt_zero',hk',hl',mul_one] at h
  rw [hi,hj,sq,sq,← mul_assoc]; exact h

theorem parallelogram (hp : 3 < p) (x y : Plane) :
    height v c f (x+y) * height v c f (x-y) = height v c f x ^ 2 * height v c f y ^ 2 :=
  le_antisymm (S.height_lower hp x y) (S.height_upper x y)

#print axioms parallelogram
end Seed
end CDHDLog.HyperII.Series
