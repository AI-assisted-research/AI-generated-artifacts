import ThetaSeed

/-! The fourfold identity bounds every torsion value using only the sixteen
half-period values. The maximum is taken at a fixed denominator. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b} {f : Plane → ℂ}

namespace Seed
variable (S : Seed c v f)
include S

theorem largest (X : Quad) : ∃ t, v (tensor f X) ≤ v (tile c f (lift2 t) X) := by
  obtain ⟨j,hj,_,he⟩ := S.relation
  obtain ⟨t,_,ht⟩ := Finset.univ.exists_max_image
    (fun t => v (tile c f (lift2 t) X)) Finset.univ_nonempty
  have hh := v.map_sum_le ht
  change v (join c f X) ≤ _ at hh
  rw [he,map_mul,hj,one_mul] at hh
  exact ⟨t,hh⟩

theorem largest_tors (X : Quad) (hx : Tors c X.1.1) :
    ∃ t, v (tensor f X) ≤ v (tensor f (turn X + diag (node c t))) := by
  obtain ⟨t,ht⟩ := S.largest X
  rw [tile_def,map_mul,map_mul,val_sign,(tors_lat c _).phase_unit v hx,one_mul,one_mul] at ht
  exact ⟨t,ht⟩

theorem double_bound {x : Plane} (hx : Tors c x) :
    ∃ t, v (f x)^4 ≤ v (f (x+x+node c t)) := by
  obtain ⟨t,ht⟩ := S.largest_tors (diag x) hx
  rw [turn_four,first,diag,diag,quad_add,zero_add,tensor_quad,tensor_quad,
    show f x*f x*f x*f x = f x^4 by ring] at ht
  simp only [map_mul,map_pow] at ht
  have he (r : Γ) : r * v (f (node c t)) ≤ r := mul_le_of_le_one_right zero_le (S.upper _)
  exact ⟨t,ht.trans ((he _).trans ((he _).trans (he _)))⟩

theorem bound {x : Plane} (hx : Tors c x) : v (f x) ≤ 1 := by
  obtain ⟨n,hn,hx⟩ := hx
  let : NeZero (n*2) := ⟨by positivity⟩
  have h : Killed c (n*2) x := by rw [mul_comm]; exact hx.mul 2
  obtain ⟨z,hz,hmax⟩ := Killed.max (c:=c) (n:=n*2) (g:=fun t => v (f t))
    (fun _ _ hy h => h.val v S.level (hy.tors (NeZero.ne _)))
  refine (hmax _ h).trans (le_of_not_gt (fun he => ?_))
  obtain ⟨u,hu⟩ := S.double_bound (hz.tors (NeZero.ne _))
  have hv := hmax _ ((hz.add hz).add ((killed_node c u).mul n))
  exact (not_lt.mpr (hu.trans hv)) (lt_self_pow₀ he (by decide))

theorem orbit_bound {x : Plane} (hx : Tors c x) (i : Grid p) : v (orbit c f i x) ≤ 1 := by
  rw [orbit,move,map_mul,map_pow,(tors_V c _).phase_unit v hx,one_pow,one_mul]
  exact S.bound (hx.add (tors_V c _)).f

theorem samples : Samples p v (tors c) (orbit c f) := by
  refine ⟨S.ord.small,?_,fun _ hx i => S.orbit_bound hx i,?_⟩
  · intro i
    ext <;> simp [nsmul_eq_mul]
  obtain ⟨t,ht⟩ := S.unit
  obtain ⟨r,hr,h⟩ := S.trace
  obtain ⟨x,hx⟩ := versch_onto c (node c t)
  have hT : Tors c x := Tors.of_mul (Fact.out : p.Prime).ne_zero
    (by rw [← fv c x,hx]; exact (tors_node c _).f)
  refine ⟨x,hT,by rw [h,hx,map_mul,hr,ht,mul_one],fun j => ?_⟩
  refine ⟨x+stepV c (rep j),hT.add (tors_V c _),phase (form c (stepV c (rep j)) x)^p,
    by rw [map_pow,(tors_V c _).phase_unit v hT,one_pow],fun i => ?_⟩
  rw [← S.level.shift_orbit S.ord.hp S.ord.ha S.ord.hb]
  rfl

#print axioms samples
end Seed
end CDHDLog.HyperII.Series
