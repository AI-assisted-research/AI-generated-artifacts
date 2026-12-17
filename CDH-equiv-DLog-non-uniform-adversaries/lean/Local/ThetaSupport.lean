import ThetaPairTiles

/-! No even theta constant can vanish on reduction. At a hypothetical
two-term sum the scalar would reduce to 2, whereas its square is 16. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

open Finset
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b} {f : Plane → ℂ}

theorem val_small_nat (hs : v p < 1) {m : ℕ} (hm : 0 < m) (hm' : m < p) :
    v m = 1 := by
  let : CharP (Res v) p := char_res v hs
  rw [← lead_ne one_ne_zero,← red,red_nat,ne_eq,CharP.cast_eq_zero_iff (Res v) p]
  exact Nat.not_dvd_of_pos_of_lt hm hm'

theorem val_two (hs : v p < 1) (hp : Odd p) : v (2:ℂ) = 1 := by
  simpa using val_int v hs (b := 2) (by simpa using odd_two_ne hp (ZMod p))

theorem scalar_not_two (hs : v p < 1) (hp : 3 < p) {j : ℂ} (hj : v j = 1)
    (hj' : j^2 = 16) : ¬ v (j-2) < 1 := by
  intro h
  have ht : v (2:ℂ) = 1 := by simpa using val_small_nat hs (m:=2) (by decide) (by omega)
  have ht' : v (3:ℂ) = 1 := by simpa using val_small_nat hs (m:=3) (by decide) hp
  have ha := (v.map_add j 2).trans (max_le hj.le ht.le)
  have hl := (mul_le_of_le_one_right (zero_le : 0 ≤ v (j-2)) ha).trans_lt h
  rw [← map_mul,show (j-2)*(j+2) = 2*2*3 by linear_combination hj',
    map_mul,map_mul,ht,ht',one_mul,one_mul] at hl
  exact lt_irrefl _ hl

namespace Seed
variable (S : Seed c v f)
include S

theorem extra_term (hp : 3 < p) {u w : T2} (hu : Active c v f u)
    (hw : Active c v f w) (hne : u ≠ w)
    (h : ∀ t, Active c v f t → Active c v f (u+w+t) → t = u ∨ t = w) : False := by
  let X := pairQuad (node c u) (node c w)
  let g (t : T2) := tile c f (lift2 t) X
  obtain ⟨j,hj,hj',he⟩ := S.relation
  have he' : (∑ t, g t) = j * tensor f X := he X
  have h₁ : g u = tensor f X := S.level.tile_left S.odd _ (S.active_sign hu) _
  have h₂ : g w = tensor f X := S.level.tile_right _ _
  have hm : w ∈ univ.erase u := mem_erase.mpr ⟨hne.symm,mem_univ _⟩
  have hh : v (∑ t ∈ (univ.erase u).erase w, g t) < 1 := by
    apply v.map_sum_lt one_ne_zero
    intro t ht
    obtain ⟨htw,ht⟩ := mem_erase.mp ht
    exact S.pair_small u w t fun hh => (h t hh.1 hh.2).elim (mem_erase.mp ht).1 htw
  rw [sum_erase_eq_sub hm,sum_erase_eq_sub (mem_univ _),he',h₁,h₂,
    show j * tensor f X - tensor f X - tensor f X = (j-2)*tensor f X by ring,
    map_mul,show v (tensor f X) = 1 from pair_weight c v f _ _ hu hw,mul_one] at hh
  exact scalar_not_two S.ord.small hp hj hj' hh

theorem support (hp : 3 < p) (t : T2) : Active c v f t ↔ color t = 1 :=
  ⟨S.active_color t,two_orbits S.unit S.rotate S.active_color
    (fun u hu => S.extra_term hp hu ((S.rotate u).mpr hu)) t⟩

theorem odd_zero {t : T2} (ht : color t = 0) : f (node c t) = 0 := by
  have he := S.level.half_parity S.odd (lift2 t) 0
  simp only [neg_zero,shifted,move,pow_one,form_zero',phase_zero,one_mul,zero_add,
    sign_color S.ord.ha,parity_lift,ht,ite_true] at he
  change f (mid c (lift2 t)) = 0
  linear_combination he/2

#print axioms support
end Seed
end CDHDLog.HyperII.Series
