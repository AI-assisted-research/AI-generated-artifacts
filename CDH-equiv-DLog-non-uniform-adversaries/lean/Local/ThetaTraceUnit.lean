import ThetaTraceValue

/-! The exact trace factor is a unit at the oriented place. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation ℂ Γ)

theorem val_phase {t : ℝ} {n : ℕ} (hn : n ≠ 0) {k : ℤ} (h : n*t = k) :
    v (phase t) = 1 := by
  apply pow_unit v (show n*2 ≠ 0 by positivity)
  rw [pow_mul,← phase_nmul,h,phase_int_sq]

theorem val_phase_rat (t : ℚ) : v (phase t) = 1 := by
  apply val_phase v t.den_nz (k := t.num)
  rw [Rat.cast_def]; have := Nat.cast_ne_zero (R:=ℝ) |>.mpr t.den_nz
  field_simp

@[simp] theorem val_sign (a : ℤ) (l : Lat) : v (sign a l) = 1 :=
  pow_unit v (by decide : 2 ≠ 0) (sign_sq _ _)

theorem val_finiteTerm (p : ℕ) (a b : ℤ) (m : Z) : v (finiteTerm p a b m) = 1 := by
  obtain ⟨r,hr⟩ := finite_rational p a b m
  rw [finiteTerm,hr,val_phase_rat]

theorem red_int (b : ℤ) : red v b = b := by
  simpa using red_coe (v:=v) (b : v.valuationSubring)

theorem val_int {p : ℕ} [Fact p.Prime] (hs : v p < 1)
    {b : ℤ} (hb : (b:ZMod p) ≠ 0) : v b = 1 := by
  let : CharP (Res v) p := char_res v hs
  rw [← lead_ne one_ne_zero,← red,red_int,ne_eq,CharP.intCast_eq_zero_iff (Res v) p]
  exact mt (CharP.intCast_eq_zero_iff (ZMod p) p b).mpr hb

theorem val_abs {p : ℕ} [Fact p.Prime] (hs : v p < 1)
    {b : ℤ} (hb : (b:ZMod p) ≠ 0) : v b.natAbs = 1 := by
  let : CharP (Res v) p := char_res v hs
  rw [← lead_ne one_ne_zero,← red,red_nat,ne_eq,CharP.cast_eq_zero_iff (Res v) p]
  rw [ne_eq,CharP.intCast_eq_zero_iff (ZMod p) p,Int.natCast_dvd] at hb
  exact hb

theorem val_gauss {p : ℕ} [Fact p.Prime] {a b : ℤ} [NeZero b.natAbs]
    (hs : v p < 1) (hp : Odd p) (ha : Odd a) (hu : (b:ZMod p) ≠ 0) :
    v (gauss p a b) = 1 := by
  have h : v (gauss p a b) ≤ 1 := v.map_sum_le fun _ _ => (val_finiteTerm v _ _ _ _).le
  have h' : v (gaussDual p a b) ≤ 1 :=
    v.map_sum_le fun _ _ => by rw [v.map_inv,val_finiteTerm,inv_one]
  refine le_antisymm h ?_
  have he := val_abs v hs hu
  rw [← gauss_product hp ha hu,map_mul] at he
  exact he.symm.le.trans (mul_le_of_le_one_right zero_le h')

variable {v}
variable {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}

structure Ordinary (c : CMRoots p a b) (v : Valuation ℂ Γ) : Prop where
  hp : Odd p
  ha : Odd a
  hb : Odd b
  hu : (b : ZMod p) ≠ 0
  small : v p < 1
  unitX : v (conj (c.x:ℂ)) = 1
  unitU : v (conj (c.u:ℂ)) = 1

theorem Ordinary.unit_trace (O : Ordinary c v) :
    ∃ r : ℂ, v r = 1 ∧ ∀ z, ∑ i, orbit c (theta c) i z = r * theta c (versch c z) := by
  let : NeZero b.natAbs := ⟨Int.natAbs_ne_zero.mpr (cyc_nonzero O.hu)⟩
  obtain ⟨r,_,h⟩ := (theta_level c).trace (theta_ne c) O.hp O.ha O.hb O.hu
  refine ⟨r,?_,h⟩
  have he := congrArg v (theta_trace_sq O.hp O.ha O.hb O.hu h)
  have ht : v (phase ((adjust p a b : ℝ)/2)) = 1 := by
    apply val_phase v (by decide : 2 ≠ 0) (k := adjust p a b)
    push_cast; ring
  simp only [map_mul,map_pow,O.unitX,O.unitU,ht,val_int v O.small O.hu,
    val_gauss v O.small O.hp O.ha O.hu,one_pow,mul_one] at he
  exact (pow_eq_one_iff_of_nonneg zero_le (by decide : 2 ≠ 0)).mp he

#print axioms Ordinary.unit_trace
end CDHDLog.HyperII.Series
