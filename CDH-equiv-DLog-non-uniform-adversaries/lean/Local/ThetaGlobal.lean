import ThetaMetric

/-! The leading term of the pth power at every complex point. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

open Finset
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b} {f : Plane → ℂ}

theorem weight_f (v : Valuation ℂ Γ) (c : CMRoots p a b) (t x : Plane) :
    weight v c (frob c t) (frob c x) = weight v c t x ^ p := by
  rw [weight,weight,form_f,phase_nmul,map_pow]

theorem Tors.of_f {x : Plane} (h : Tors c (frob c x)) : Tors c x :=
  Tors.of_mul (Fact.out : p.Prime).ne_zero (by rw [← vf c]; exact h.v)

namespace Seed
variable (S : Seed c v f)
include S

theorem orbit_height (hp : 3 < p) (x : Plane) (i : Grid p) :
    v (orbit c f i x) ≤ height v c f (frob c x) := by
  let t := stepV c (rep i)
  have he : orbit c f i x = move c 1 (frob c t) f (frob c x) := by
    rw [orbit,move,move,pow_one,map_add,form_f,phase_nmul]
  rw [he]
  change sizeAt v c f (frob c x) (frob c t) ≤ _
  rw [sizeAt_eq]
  exact (mul_le_mul_right (val_le v c f _) _).trans_eq
    (S.height_translate hp _ (tors_V c (rep i)).f)

theorem close_all (hp : 3 < p) : ∃ u : ℂ, v u = 1 ∧
    ∀ x, v (f x ^ p - u * f (frob c x)) < height v c f (frob c x) := by
  obtain ⟨D,hD,h₀,hs⟩ := S.central
  refine ⟨D 0,h₀,fun x => ?_⟩
  rw [← hD,combination,← show orbit c f 0 x = f (frob c x) by rw [orbit_zero],
    ← Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  apply v.map_sum_lt (S.height_pos _).ne'
  intro i hi
  rw [map_mul]
  exact (mul_le_mul_right (S.orbit_height hp x i) _).trans_lt
    (mul_lt_of_lt_one_left (S.height_pos _) (hs _ (Finset.mem_erase.mp hi).1))

theorem global_upper (hp : 3 < p) (x : Plane) :
    v (f x)^p ≤ height v c f (frob c x) := by
  obtain ⟨u,hu,h⟩ := S.close_all hp
  have he := v.map_add (f x^p - u*f (frob c x)) (u*f (frob c x))
  rw [sub_add_cancel,map_pow,map_mul,hu,one_mul] at he
  exact he.trans (max_le (h x).le (val_le _ _ _ _))

theorem upper_f (hp : 3 < p) (x : Plane) : height v c f x ^ p ≤ height v c f (frob c x) := by
  obtain ⟨t,ht⟩ := height_eq v c f x
  rw [ht,sizeAt_eq,mul_pow,← weight_f v c]
  apply (mul_le_mul_right (S.global_upper hp _) _).trans
  rw [map_add,S.height_translate hp _ (tors_node c _).f]

theorem height_f (hp : 3 < p) (x : Plane) :
    height v c f (frob c x) = height v c f x ^ p := by
  obtain ⟨i,hi⟩ := height_eq v c f (frob c x)
  obtain ⟨t,ht⟩ := frob_onto c (node c i)
  have ht' : Tors c t := Tors.of_f (by rw [ht]; exact tors_node c i)
  have he : v (f (frob c (x+t))) = height v c f (frob c (x+t)) := by
    apply mul_left_cancel₀ (weight_pos v c (node c i) (frob c x)).ne'
    rw [map_add,ht,S.height_translate hp _ (tors_node c i)]
    exact (sizeAt_eq v c f _ _).symm.trans hi.symm
  obtain ⟨u,hu,h⟩ := S.close_all hp
  have hv := (val_eq_iff (h (x+t))).mpr (by rw [map_mul,hu,one_mul,he])
  rw [map_pow] at hv
  refine le_antisymm ?_ (S.upper_f hp _)
  have hh := pow_le_pow_left₀ zero_le (val_le v c f (x+t)) p
  rw [hv,map_add] at hh
  have hh' := mul_le_mul_right hh (weight v c t x ^ p)
  rw [← mul_pow,S.height_translate hp _ ht',← weight_f v c,
    S.height_translate hp _ ht'.f] at hh'
  exact hh'

#print axioms height_f
end Seed
end CDHDLog.HyperII.Series
