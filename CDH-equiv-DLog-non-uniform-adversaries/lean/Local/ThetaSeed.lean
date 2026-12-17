import ThetaModulo
import ThetaRelation

/-! A theta section normalized by the largest of the sixteen theta constants. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

open Filter Topology
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b} {f : Plane → ℂ}

theorem Hol.two_nonzero {n : ℕ} (h : Hol c n f) (hn : f ≠ 0) (x : Plane) :
    ∃ y z, y+z = x ∧ f y ≠ 0 ∧ f z ≠ 0 := by
  obtain ⟨t,ht⟩ := Function.ne_iff.mp hn
  change f t ≠ 0 at ht
  let L (w : ℂ) := x-t + w • (t-(x-t))
  have L₀ : L 0 = x-t := by simp [L]
  have L₁ : L 1 = t := by simp [L]
  have hL : Differentiable ℂ L := by unfold L; fun_prop
  let G (w : ℂ) := wt c (L w)^n * f (L w)
  have hg : Differentiable ℂ G := (show Differentiable ℂ _ from h).comp hL
  have ha : AnalyticOnNhd ℂ G Set.univ := fun z _ => hg.analyticAt z
  have hu : Continuous (fun w => f (x-L w)) := h.cont.comp (continuous_const.sub hL.continuous)
  have ht' : ∀ᶠ w in 𝓝 (0:ℂ), f (x-L w) ≠ 0 :=
    hu.continuousAt.eventually_ne (by simpa [L₀] using ht)
  by_contra! hh
  have he : G =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [ht'] with w hw
    simp [G,hh _ _ (sub_add_cancel x (L w)) hw]
  have hz := congrFun (ha.eq_of_eventuallyEq analyticOnNhd_const he) 1
  simp [G,L₁,ht] at hz

theorem Level.nonzero_shift (hf : Level c 1 f) (ho : ∀ z, f (-z) = -f z)
    (hn : f ≠ 0) (x : Plane) : ∃ t, f (x+node c t) ≠ 0 := by
  obtain ⟨y,z,he,hy,hz⟩ := hf.hol.two_nonzero hn x
  obtain ⟨j,hj,h⟩ := hf.riemann ho hn
  have hj' : j ≠ 0 := fun h' => by norm_num [h'] at hj
  by_contra! ht
  have hv : join c f (quad y y z z) = 0 := by
    apply Finset.sum_eq_zero
    intro u _
    rw [tile_def,turn_pair,he]
    unfold node at ht
    simp [tensor,diag,quad,ht]
  rw [h,tensor_quad] at hv
  exact (by simp [hj',hy,hz] at hv)

structure Seed (c : CMRoots p a b) (v : Valuation ℂ Γ) (f : Plane → ℂ) : Prop where
  ord : Ordinary c v
  level : Level c 1 f
  odd : ∀ z, f (-z) = -f z
  unit : ∃ u, v (f (node c u)) = 1
  upper : ∀ u, v (f (node c u)) ≤ 1
  trace : ∃ r : ℂ, v r = 1 ∧ ∀ z, ∑ i, orbit c f i z = r * f (versch c z)

theorem Ordinary.seed (O : Ordinary c v) : ∃ f, Seed c v f := by
  have h := theta_level c
  obtain ⟨u,hu⟩ := h.nonzero_shift (theta_odd c O.ha) (theta_ne c) 0
  rw [zero_add] at hu
  obtain ⟨t,_,ht⟩ := Finset.univ.exists_max_image (fun u => v (theta c (node c u)))
    Finset.univ_nonempty
  let r := theta c (node c t)
  have hr : 0 < v r := (v.pos_iff.mpr hu).trans_le (ht _ (Finset.mem_univ _))
  refine ⟨fun z => r⁻¹ * theta c z,O,h.smul _,fun z => by rw [theta_odd c O.ha,mul_neg],
    ⟨t,?_⟩,fun i => ?_,?_⟩
  · change v (r⁻¹*r) = 1
    rw [inv_mul_cancel₀ (v.pos_iff.mp hr),map_one]
  · rw [map_mul,v.map_inv,inv_mul_le_iff₀ hr,mul_one]
    exact ht _ (Finset.mem_univ _)
  · obtain ⟨w,hw,hv⟩ := O.unit_trace
    refine ⟨w,hw,fun z => ?_⟩
    rw [mul_left_comm w,← hv,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [orbit,orbit,move,move,mul_left_comm]

theorem Seed.ne (S : Seed c v f) : f ≠ 0 := by
  obtain ⟨t,ht⟩ := S.unit
  exact fun h => by simp [h] at ht

theorem Seed.relation (S : Seed c v f) :
    ∃ j : ℂ, v j = 1 ∧ j^2 = 16 ∧ ∀ X, join c f X = j * tensor f X := by
  obtain ⟨j,hj,h⟩ := S.level.riemann S.odd S.ne
  have ht : v (2:ℂ) = 1 := by
    simpa using val_int v S.ord.small (b := 2) (by simpa using odd_two_ne S.ord.hp (ZMod p))
  refine ⟨j,?_,hj,h⟩
  apply (pow_eq_one_iff_of_nonneg zero_le (by decide : 2 ≠ 0)).mp
  rw [← map_pow,hj,show (16:ℂ) = 2^4 by norm_num,map_pow,ht,one_pow]

#print axioms Ordinary.seed
end CDHDLog.HyperII.Series
