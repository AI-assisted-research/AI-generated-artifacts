import ThetaNull

/-! Multiplier law for a translation acting trivially on the Kummer map. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

theorem k_cross (x t w : Plane) :
    D.K (x+t) w * D.K (x-t) w = D.K x (t+w) * D.K x (t-w) := by
  unfold K
  rw [← add_assoc,← sub_sub,← add_sub_assoc,sub_sub_eq_add_sub,sub_add_eq_add_sub]
  ring

variable {z : Plane} (hz : z ∈ D.null)

def ratio (x : Plane) := (D.null_shift hz x).choose

theorem ratio_ne (x : Plane) : D.ratio hz x ≠ 0 := (D.null_shift hz x).choose_spec.1
theorem ratio_spec (x t : Plane) :
    D.K (x+z) t = D.ratio hz x * D.K x t := (D.null_shift hz x).choose_spec.2 t

theorem ratio_pair (x t : Plane) :
    D.ratio hz (x+t) * D.ratio hz (x-t) = D.ratio hz x ^ 2 := by
  obtain ⟨i,h₁,h₂⟩ := D.common_node (x+t) (x-t)
  let w := node c i
  have he := D.k_cross (x+z) t w
  rw [add_right_comm,add_sub_right_comm,D.ratio_spec hz,D.ratio_spec hz,
    D.ratio_spec hz,D.ratio_spec hz] at he
  apply mul_right_cancel₀ (mul_ne_zero h₁ h₂)
  change _ * (D.K (x+t) w * D.K (x-t) w) = _ * (D.K (x+t) w * D.K (x-t) w)
  calc
    _ = D.ratio hz x ^2 * (D.K x (t+w) * D.K x (t-w)) := by linear_combination he
    _ = _ := by rw [D.k_cross]

theorem ratio_add (x y : Plane) :
    D.ratio hz (x+y) * D.ratio hz 0 = D.ratio hz x * D.ratio hz y := by
  have he := D.ratio_pair hz (half (x+y)) (half (x+y))
  rw [half_plus,sub_self] at he
  rw [he,← D.ratio_pair hz (half (x+y)) (x-half (x+y)),add_sub_cancel,
    sub_sub_eq_add_sub,half_plus,add_sub_cancel_left]

def char (x : Plane) := D.ratio hz x / D.ratio hz 0
theorem char_add (x y : Plane) : D.char hz (x+y) = D.char hz x * D.char hz y := by
  unfold char
  rw [div_mul_div_comm]
  field_simp [D.ratio_ne hz]
  exact D.ratio_add hz x y

theorem char_nsmul (n : ℕ) (x : Plane) : D.char hz (n • x) = D.char hz x ^ n := by
  induction n with
  | zero => rw [zero_smul,pow_zero,char,div_self (D.ratio_ne hz _)]
  | succ n ih => rw [succ_nsmul,D.char_add,ih,pow_succ]

theorem char_lat (l : Lat) : D.char hz (lat c l) = chi v c z (lat c l)^2 := by
  obtain ⟨i,hi⟩ := D.k_some 0
  rw [char,div_eq_iff (D.ratio_ne hz _)]
  apply mul_right_cancel₀ hi
  have he := D.ratio_spec hz (lat c l) (node c i)
  rw [add_comm,D.k_period,← zero_add (lat c l),D.k_period 0,chi_zero,one_pow,one_mul,
    zero_add] at he
  rw [← he,mul_assoc,← D.ratio_spec hz,zero_add]

#print axioms char_lat

end Normalized
end CDHDLog.HyperII.Series
