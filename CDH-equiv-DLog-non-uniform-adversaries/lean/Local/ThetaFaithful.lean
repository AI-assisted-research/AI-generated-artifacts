import ThetaCommutator

/-! Odd torsion of order prime to the residue characteristic is preserved. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

include D in
theorem ac_root {n : ℕ} (hn : ¬ p ∣ n) {x : ℂ} (hx : x^n = 1) (he : ac v x = 1) :
    x = 1 := by
  let : CharP (Res v) p := D.charP
  have hn' : n ≠ 0 := fun h => hn (h ▸ dvd_zero p)
  have hv := pow_unit v hn' hx
  have hg := geom_eq hv.le v.map_one.le (show red v x = red v 1 by
    rw [red_one,red,lead_eq hv,he]) n
  have hh := geom_sum₂_mul x 1 n
  rw [hx,one_pow,sub_self] at hh
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp hh).resolve_left
  intro h
  rw [h,red_one,one_pow,mul_one,red,lead_zero] at hg
  exact hn ((CharP.cast_eq_zero_iff _ p _).mp hg.symm)

theorem integral_pair {z : Plane} (hz : z ∈ D.null) {n : ℕ} (ho : Odd n) (hn : ¬ p ∣ n)
    (ht : Killed c n z) (l : Lat) : ∃ k : ℤ, form c z (lat c l) = k := by
  let x := phase (form c z (lat c l))^2
  have hx : x^n = 1 := by
    obtain ⟨m,hm⟩ := ht
    dsimp only [x]
    rw [pow_right_comm,← phase_nmul,← form_nsmul,hm,form_lat,phase_int_sq]
  have he : ac v x ^ 2 = 1 := by
    dsimp [x]
    rw [map_pow]
    exact D.char_killed hz (n:=n) (fun h => hn (h ▸ dvd_zero p)) ht l
  have he' : ac v x ^ n = 1 := by rw [← map_pow,hx,map_one]
  obtain ⟨m,hm⟩ := ho
  rw [hm,pow_succ,pow_mul,he,one_pow,one_mul] at he'
  have hu := D.ac_root hn hx he'
  dsimp only [x] at hu
  rw [← phase_nmul,Nat.cast_ofNat,phase_one_iff] at hu
  obtain ⟨k,hk⟩ := hu
  exact ⟨k,mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) hk⟩

theorem form_detect {z : Plane} (h : ∀ l, ∃ k : ℤ, form c z (lat c l) = k) :
    Rel c z 0 := by
  obtain ⟨w,rfl⟩ := (loc_bijective c).surjective z
  have h' (l : Lat) : ∃ k : ℤ, alt (a:ℝ) w (castL l) = k := by
    rw [← form_loc c]
    exact h l
  obtain ⟨i,hi⟩ := h' ((0,0),(a,-1))
  obtain ⟨j,hj⟩ := h' ((0,0),(-1,0))
  obtain ⟨k,hk⟩ := h' ((-a,1),(0,0))
  obtain ⟨l,hl⟩ := h' ((1,0),(0,0))
  refine ⟨((i,j),(k,l)),?_⟩
  rw [zero_add]
  change loc c w = loc c (castL _)
  congr 1
  simp [alt,pair,castL,castZ] at hi hj hk hl ⊢
  ext <;> simp only [← hi,← hj,← hk,← hl] <;> ring

theorem faithful {z : Plane} (hz : z ∈ D.null) {n : ℕ} (ho : Odd n) (hn : ¬ p ∣ n)
    (ht : Killed c n z) : Rel c z 0 := form_detect (D.integral_pair hz ho hn ht)

#print axioms faithful

end Normalized
end CDHDLog.HyperII.Series
