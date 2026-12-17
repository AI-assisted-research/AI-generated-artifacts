import ThetaSupport

/-! The maximum over normalized half-period translates. The phase factors
must be retained for points of infinite order. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

open Finset
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation ℂ Γ)
    {p : ℕ} [Fact p.Prime] {a b : ℤ} (c : CMRoots p a b) (f : Plane → ℂ)

def weight (t x : Plane) := v (phase (form c t x))
def sizeAt (x t : Plane) := v (move c 1 t f x)
def height (x : Plane) :=
  univ.sup' univ_nonempty (fun u : T2 => sizeAt v c f x (node c u))

theorem weight_pos (t x : Plane) : 0 < weight v c t x := v.pos_iff.mpr (phase_ne _)
@[simp] theorem weight_zero (x : Plane) : weight v c 0 x = 1 := by simp [weight]
@[simp] theorem weight_zero' (x : Plane) : weight v c x 0 = 1 := by simp [weight]
@[simp] theorem weight_self (x : Plane) : weight v c x x = 1 := by simp [weight]
@[simp] theorem weight_add (x y z : Plane) :
    weight v c (x+y) z = weight v c x z * weight v c y z := by simp [weight,phase_add]
@[simp] theorem weight_add' (x y z : Plane) :
    weight v c x (y+z) = weight v c x y * weight v c x z := by simp [weight,phase_add]
@[simp] theorem weight_neg (x y : Plane) : weight v c (-x) y = (weight v c x y)⁻¹ := by
  simp [weight,phase_neg,v.map_inv]
@[simp] theorem weight_neg' (x y : Plane) : weight v c x (-y) = (weight v c x y)⁻¹ := by
  simp [weight,phase_neg,v.map_inv]

theorem weight_swap (x y : Plane) : weight v c x y = (weight v c y x)⁻¹ := by
  rw [weight,form_swap,phase_neg,v.map_inv]; rfl

theorem weight_nsmul (n : ℕ) (x y : Plane) :
    weight v c (n • x) y = (weight v c x y)^n := by rw [weight,weight,form_nsmul,phase_nmul,map_pow]

theorem sizeAt_eq (x t : Plane) :
    sizeAt v c f x t = weight v c t x * v (f (x+t)) := by
  rw [sizeAt,move,pow_one,map_mul]; rfl

@[simp] theorem sizeAt_zero (x : Plane) : sizeAt v c f x 0 = v (f x) := by simp [sizeAt]
@[simp] theorem sizeAt_zero' (t : Plane) : sizeAt v c f 0 t = v (f t) := by simp [sizeAt_eq]

theorem node_le (x : Plane) (u : T2) : sizeAt v c f x (node c u) ≤ height v c f x :=
  le_sup' (fun t => sizeAt v c f x (node c t)) (mem_univ u)

theorem val_le (x : Plane) : v (f x) ≤ height v c f x := by simpa using node_le v c f x 0

theorem height_eq (x : Plane) : ∃ t, height v c f x = sizeAt v c f x (node c t) := by
  obtain ⟨t,_,ht⟩ := Finset.exists_mem_eq_sup' univ_nonempty
    (fun t => sizeAt v c f x (node c t))
  exact ⟨t,ht⟩

variable {v c f} {x y : Plane}

theorem sizeAt_add (v : Valuation ℂ Γ) (f : Plane → ℂ) (z : Plane)
    (hx : Tors c x) (hy : Tors c y) :
    sizeAt v c f z (x+y) = weight v c x z * sizeAt v c f (z+x) y := by
  simp only [sizeAt_eq,weight_add,weight_add',add_assoc]
  rw [show weight v c y x = 1 from hy.phase_unit v hx,mul_one,mul_assoc]

theorem Level.size_period (hf : Level c 1 f) (v : Valuation ℂ Γ)
    (z : Plane) (l : Lat) : sizeAt v c f z (lat c l) = v (f z) := by
  rw [sizeAt,hf.act,pow_one,map_mul,val_sign,one_mul]

theorem Rel.size_eq (he : Rel c x y) (hf : Level c 1 f) (v : Valuation ℂ Γ)
    (z : Plane) (hy : Tors c y) : sizeAt v c f z x = sizeAt v c f z y := by
  obtain ⟨l,rfl⟩ := he
  rw [sizeAt_add v f z hy (tors_lat c l),hf.size_period,sizeAt_eq]

theorem Level.half_le (hf : Level c 1 f) (v : Valuation ℂ Γ)
    (z : Plane) (hx : Killed c 2 x) : sizeAt v c f z x ≤ height v c f z := by
  obtain ⟨l,hl⟩ := hx
  have he := cancel_nsmul (by decide : 2 ≠ 0) (hl.trans (double_mid c l).symm)
  rw [he,(node_mid c l).size_eq hf v z (tors_node c _)]
  exact node_le _ _ _ _ _

theorem Seed.height_pos (S : Seed c v f) (x : Plane) : 0 < height v c f x := by
  obtain ⟨t,ht⟩ := S.level.nonzero_shift S.odd S.ne x
  exact lt_of_lt_of_le (by rw [sizeAt_eq]; exact mul_pos (weight_pos _ _ _ _) (v.pos_iff.mpr ht))
    (node_le v c f x t)

theorem Seed.height_zero (S : Seed c v f) : height v c f 0 = 1 := by
  obtain ⟨t,ht⟩ := S.unit
  obtain ⟨u,hu⟩ := height_eq v c f 0
  exact le_antisymm (by rw [hu,sizeAt_zero']; exact S.upper u)
    (by simpa only [sizeAt_zero',ht] using node_le v c f 0 t)

#print axioms Seed.height_pos
end CDHDLog.HyperII.Series
