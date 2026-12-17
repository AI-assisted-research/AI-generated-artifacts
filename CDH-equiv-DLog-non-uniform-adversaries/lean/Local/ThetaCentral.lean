import ThetaBound
import ThetaConcentration

/-! Applying the coefficient test to p-fold products with zero total translation. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b} {f : Plane → ℂ}

theorem barycenter (k : ℕ) {x y z : Plane} (he : (k+1) • z = x + k • y) :
    (x-z) + k • (y-z) = 0 := by
  rw [smul_sub,show x-z+(k • y-k • z) = (x+k • y)-(k • z+z) by abel,
    ← he,add_smul,one_smul,sub_self]

theorem move_center (k : ℕ) {x y z : Plane} (he : (k+1) • z = x + k • y)
    (u : Plane) (c : CMRoots p a b) (f : Plane → ℂ) :
    move c (k+1) u (fun w => f (w+(x-z))*f (w+(y-z))^k) z =
    move c 1 u f x * move c 1 u f y ^ k := by
  rw [move,move,move,pow_one,pow_one,← phase_nmul,← form_nsmul',he,
    form_add',form_nsmul',phase_add,phase_nmul,
    show z+u+(x-z) = x+u by abel,show z+u+(y-z) = y+u by abel,mul_pow]
  ring

namespace Seed
variable (S : Seed c v f)
include S

theorem mixed (l : Z) :
    Mixed p v (tors c) (orbit c f) f (move c 1 (stepF c l) f) (fun i => eigen c i l) := by
  intro x hx y hy
  change Tors c x at hx
  change Tors c y at hy
  let k := p-1
  let z := divide p (x+k • y)
  have he : k+1 = p := Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le
  have hn := (Fact.out : p.Prime).ne_zero
  have hz : Tors c z := (hx.add (hy.nsmul k)).divide hn
  have hc : (k+1) • z = x+k • y := by rw [he,mul_divide hn]
  have h := S.level.product S.level k _ _ (barycenter k hc)
  rw [he] at h
  obtain ⟨D,hD⟩ := S.level.expand S.ne S.ord.hp S.ord.ha S.ord.hb S.ord.hu h
  refine ⟨z,D,hz,fun w hw => ?_,?_,?_⟩
  · change Tors c w at hw
    rw [hD,map_mul,map_pow]
    exact (mul_le_of_le_one_left zero_le (S.bound (hw.add (hx.sub hz)))).trans
      (pow_le_one₀ zero_le (S.bound (hw.add (hy.sub hz))))
  · rw [hD,add_sub_cancel,add_sub_cancel]
  · have hh := S.level.eigen_comb Finset.univ D l z
    change move _ _ _ (combination _ _) _ = _ at hh
    have hh' := move_center k hc (stepF c l) c f
    rw [he] at hh'
    rw [funext hD,hh'] at hh
    exact hh.symm

theorem central : ∃ D : Grid p → ℂ,
    (∀ x, combination (orbit c f) D x = f x^p) ∧ v (D 0) = 1 ∧ ∀ i, i ≠ 0 → v (D i) < 1 := by
  obtain ⟨D,hD⟩ := S.level.power_expand S.ne S.ord.hp S.ord.ha S.ord.hb S.ord.hu
  obtain ⟨t,ht⟩ := S.unit
  refine ⟨D,hD,S.samples.central (fun _ hx => S.bound hx) ⟨_,tors_node c t,ht⟩
    (fun x _ => hD x) (fun x _ => ?_) (fun i hi => ?_)⟩
  · rw [S.level.neg_comb S.ord.hp S.ord.ha S.ord.hb S.odd,hD,S.odd,S.ord.hp.neg_pow,neg_neg]
  · obtain ⟨l,hl⟩ := eigen_neg c S.ord.hp S.ord.hu hi
    refine ⟨fun j => eigen c j l,move c 1 (stepF c l) f,fun j => eigen_pow c j l,
      hl,fun x hx => ?_,fun x _ => ?_,S.mixed l⟩
    · change Tors c x at hx
      rw [move,pow_one,map_mul,(tors_F c _).phase_unit v hx,one_mul]
      exact S.bound (hx.add (tors_F c _))
    · have he := S.level.eigen_comb Finset.univ D l x
      change move _ _ _ (combination _ _) _ = _ at he
      rw [funext hD,move] at he
      rw [move,pow_one,mul_pow]
      exact he.symm

theorem tors_frobenius : ∃ u : ℂ, v u = 1 ∧
    ∀ x, Tors c x → v (f x ^ p - u * f (frob c x)) < 1 := by
  obtain ⟨D,hD,h₀,hs⟩ := S.central
  refine ⟨D 0,h₀,fun x hx => ?_⟩
  rw [← hD,combination,← show orbit c f 0 x = f (frob c x) by rw [orbit_zero],
    ← Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  apply v.map_sum_lt one_ne_zero
  intro i hi
  rw [map_mul]
  exact (mul_le_of_le_one_right zero_le (S.orbit_bound hx i)).trans_lt
    (hs _ (Finset.mem_erase.mp hi).1)

#print axioms tors_frobenius
end Seed
end CDHDLog.HyperII.Series
