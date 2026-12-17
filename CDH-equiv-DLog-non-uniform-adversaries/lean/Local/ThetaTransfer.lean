import ThetaBasis

/-! The sum of the translates is a scalar times the Verschiebung pullback. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

open Finset
variable {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    {f : Plane → ℂ}

theorem Level.step_comb (hf : Level c 1 f) (hp : Odd p) (ha : Odd a) (hb : Odd b)
    (j : Grid p) (D : Grid p → ℂ) (x : Plane) :
    move c p (stepV c (rep j)) (combination (orbit c f) D) x =
    combination (orbit c f) (fun i => D (i-j)) x := by
  rw [move,combination,combination,Finset.mul_sum,
    ← Equiv.sum_comp (Equiv.addRight j) (fun i => D (i-j) * orbit c f i x)]
  apply sum_congr rfl
  intro i _
  simp only [Equiv.coe_addRight,add_sub_cancel_right]
  rw [← hf.shift_orbit hp ha hb,move,mul_left_comm]

theorem Level.trace (hf : Level c 1 f) (hn : f ≠ 0) (hp : Odd p) (ha : Odd a) (hb : Odd b)
    (hu : (b:ZMod p) ≠ 0) :
    ∃ r : ℂ, r ≠ 0 ∧ ∀ z, ∑ i, orbit c f i z = r * f (versch c z) := by
  obtain ⟨D,hD⟩ := hf.expand hn hp ha hb hu (hf.pullV hp ha hb)
  have he : combination (orbit c f) D = fun x => f (versch c x) := funext hD
  have hc (j : Grid p) : D j = D 0 := by
    have hh := hf.orbit_inj hn hp hu (D:=D) (E:=fun i => D (i-j))
      (fun x => by rw [← hf.step_comb hp ha hb,he,hf.fixedV])
    simpa using congrFun hh j
  have hv (z : Plane) : D 0 * (∑ i, orbit c f i z) = f (versch c z) := by
    rw [← hD z,combination,mul_sum]
    exact sum_congr rfl fun i _ => by rw [hc i]
  have hne : D 0 ≠ 0 := by
    intro h; apply hn
    funext x; obtain ⟨z,rfl⟩ := versch_onto c x
    rw [← hv,h,zero_mul]; rfl
  exact ⟨(D 0)⁻¹,inv_ne_zero hne,fun z => by rw [← hv,inv_mul_cancel_left₀ hne]⟩

theorem Level.neg_comb (hf : Level c 1 f) (hp : Odd p) (ha : Odd a) (hb : Odd b)
    (ho : ∀ x, f (-x) = -f x) (D : Grid p → ℂ) (x : Plane) :
    combination (orbit c f) (fun i => D (-i)) x = -combination (orbit c f) D (-x) := by
  rw [combination,combination,← Equiv.sum_comp (Equiv.neg (Grid p))
    (fun i => D (-i) * orbit c f i x)]
  simp [hf.neg_orbit hp ha hb ho]

theorem Level.power_expand (hf : Level c 1 f) (hn : f ≠ 0) (hp : Odd p) (ha : Odd a)
    (hb : Odd b) (hu : (b:ZMod p) ≠ 0) :
    ∃ D, ∀ x, combination (orbit c f) D x = f x ^ p :=
  hf.expand hn hp ha hb hu (by simpa only [one_mul] using hf.pow p)

#print axioms Level.trace
end CDHDLog.HyperII.Series
