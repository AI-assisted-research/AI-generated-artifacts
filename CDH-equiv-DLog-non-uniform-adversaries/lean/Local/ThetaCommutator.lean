import ThetaFactorLaw

/-! The commutator obstruction on a point of finite order in the kernel. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

theorem ratio_sum {z t : Plane} (hz : z ∈ D.null) (ht : t ∈ D.null) (x : Plane) :
    D.ratio (D.null.add_mem hz ht) x = D.ratio ht (x+z) * D.ratio hz x := by
  obtain ⟨i,hi⟩ := D.k_some x
  apply mul_right_cancel₀ hi
  rw [← D.ratio_spec,mul_assoc,← D.ratio_spec,← D.ratio_spec,add_assoc]

theorem char_sum {z t : Plane} (hz : z ∈ D.null) (ht : t ∈ D.null) (x : Plane) :
    D.char (D.null.add_mem hz ht) x = D.char hz x * D.char ht x := by
  unfold char
  rw [D.ratio_sum hz ht,D.ratio_sum hz ht,zero_add]
  field_simp [D.ratio_ne]
  linear_combination D.ratio_add ht x z

theorem ratio_period (l : Lat) (x : Plane) :
    D.ratio (D.lat_mem l) x = chi v c x (lat c l)^2 := by
  obtain ⟨i,hi⟩ := D.k_some x
  apply mul_right_cancel₀ hi
  rw [← D.ratio_spec,D.k_period]

theorem char_period (l : Lat) (x : Plane) :
    D.char (D.lat_mem l) x = chi v c x (lat c l)^2 := by
  rw [char,D.ratio_period,D.ratio_period,chi_zero,one_pow,div_one]

theorem char_mul {z : Plane} (hz : z ∈ D.null) (n : ℕ) (x : Plane) :
    D.char (D.null.nsmul_mem hz n) x = D.char hz x ^ n := by
  induction n with
  | zero =>
    have he (h : (0:Plane) ∈ D.null) : D.char h x = 1 := by
      have hh := D.char_period 0 x
      simp only [map_zero,chi_zero',one_pow] at hh
      exact hh
    simp only [zero_smul,pow_zero]
    apply he
  | succ n ih =>
    simp only [succ_nsmul,pow_succ]
    exact (D.char_sum (D.null.nsmul_mem hz n) hz x).trans (by rw [ih])

theorem char_killed {z : Plane} (hz : z ∈ D.null) {n : ℕ} (hn : n ≠ 0)
    (ht : Killed c n z) (l : Lat) : (chi v c z (lat c l)^2)^2 = 1 := by
  obtain ⟨m,hm⟩ := ht
  let x := divide n (lat c l)
  have he := D.char_mul hz n x
  simp only [hm] at he
  rw [← D.char_nsmul,show n • x = lat c l from mul_divide hn _,D.char_lat,
    D.char_period,← hm,chi_nsmul',← chi_nsmul,show n • x = lat c l from mul_divide hn _,
    chi_swap,inv_pow] at he
  rw [sq]
  conv_lhs => lhs; rw [← he]
  exact inv_mul_cancel₀ (pow_ne_zero _ (chi_ne _ _ _ _))

#print axioms char_killed

end Normalized
end CDHDLog.HyperII.Series
