import ThetaTiles

/-! Character orthogonality for the half-period translations. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

@[simp] theorem card_T2 : Fintype.card T2 = 16 := by
  simp [T2,Block,Pair]

theorem alt_nondeg (a : ZMod 2) {u : T2} (hu : u ≠ 0) : ∃ t, alt a u t = 1 :=
  (by decide : ∀ a : ZMod 2, ∀ u : T2, u ≠ 0 → ∃ t, alt a u t = 1) a u hu

theorem alt_add {R : Type} [CommRing R] (a : R) (u v w : Block R) :
    alt a (u+v) w = alt a u w + alt a v w := by simp [alt]; ring

theorem alt_add' {R : Type} [CommRing R] (a : R) (u v w : Block R) :
    alt a u (v+w) = alt a u v + alt a u w := by simp [alt]; ring

theorem alt_flip {R : Type} [CommRing R] (a : R) (u v : Block R) :
    alt a u v = -alt a v u := by unfold alt; rw [pair_swap a u.2,pair_swap a u.1]; ring

theorem phase_alt (a : ℤ) (l m : Lat) :
    phase (alt a l m : ℤ) = if alt (a:ZMod 2) (parity l) (parity m) = 0 then 1 else -1 := by
  split_ifs with h
  · have hh : ((alt a l m : ℤ) : ZMod 2) = ((0:ℤ) : ZMod 2) := by rw [alt_parity,h]; simp
    rw [phase_int_congr hh]; simp
  · have hh : ((alt a l m : ℤ) : ZMod 2) = ((1:ℤ) : ZMod 2) := by
      rw [alt_parity,Int.cast_one]
      exact (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) _ h
    rw [phase_int_congr hh,phase_int]; simp

theorem sum_alt (a : ℤ) (u : T2) :
    (∑ t : T2, phase (alt a (lift2 u) (lift2 t) : ℤ)) = if u = 0 then 16 else 0 := by
  split_ifs with hu
  · simp [hu,alt]
  obtain ⟨v,hv⟩ := alt_nondeg (a:ZMod 2) hu
  let g (t : T2) := phase (alt a (lift2 u) (lift2 t) : ℤ)
  have he (t : T2) : g (t+v) = -g t := by
    simp only [g,phase_alt,parity_lift,alt_add',hv]
    generalize alt (a:ZMod 2) u t = z
    rcases (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) z with rfl|rfl <;>
      simp [CharTwo.add_self_eq_zero]
  have hh := Equiv.sum_comp (Equiv.addRight v) g
  simp only [Equiv.coe_addRight,he,Finset.sum_neg_distrib] at hh
  change ∑ t : T2, g t = 0
  linear_combination -hh/2

#print axioms sum_alt
end CDHDLog.HyperII.Series
