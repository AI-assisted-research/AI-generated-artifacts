import ThetaFactorLaw

/-! Action of a null translation on the reduced theta function. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

variable {z : Plane} (hz : z ∈ D.null)

def halfChar (x : Plane) := D.char hz (half x)

theorem halfChar_ne (x : Plane) : D.halfChar hz x ≠ 0 :=
  div_ne_zero (D.ratio_ne _ _) (D.ratio_ne _ _)
theorem halfChar_add (x y : Plane) :
    D.halfChar hz (x+y) = D.halfChar hz x * D.halfChar hz y := by
  rw [halfChar,half_add,D.char_add]; rfl

theorem th_factor :
    ∃ k : Res v, k ≠ 0 ∧ ∀ x, D.th (x+z) = k * D.halfChar hz x * D.th x := by
  obtain ⟨i,hi⟩ := D.k_some 0
  let t := node c i
  have ht : D.th t ≠ 0 := by simpa [t,D.k_zero'] using hi
  have hu : D.th (t+z) ≠ 0 := mt ((D.null_shift hz t).cut.mp) ht
  refine ⟨_,div_ne_zero (mul_ne_zero (mul_ne_zero (D.halfChar_ne hz t)
    (D.ratio_ne hz 0)) ht) hu,fun x => ?_⟩
  have he := D.ratio_spec hz (half (x+t)) (half x-half t)
  rw [K,K,add_right_comm,add_sub_right_comm,half_add,add_add_sub_cancel,
    add_sub_sub_cancel,half_plus,half_plus] at he
  have hf : D.ratio hz (half x+half t) = D.halfChar hz x * D.halfChar hz t * D.ratio hz 0 := by
    rw [← D.halfChar_add,halfChar,char,half_add,div_mul_cancel₀ _ (D.ratio_ne hz _)]
  rw [hf] at he
  field_simp
  linear_combination he

theorem halfChar_lat (l : Lat) : D.halfChar hz (lat c l) = chi v c z (lat c l) := by
  obtain ⟨k,hk,h⟩ := D.th_factor hz
  obtain ⟨i,hi⟩ := D.k_some 0
  have ht : D.th (node c i) ≠ 0 := by simpa using hi
  have he := h (node c i + lat c l)
  rw [add_right_comm,D.th_period,h,D.halfChar_add,D.th_period,chi_add] at he
  field_simp [D.halfChar_ne hz] at he
  exact he.symm

def delta (t : Plane) := D.halfChar hz t * chi v c t z

theorem delta_add (x y : Plane) : D.delta hz (x+y) = D.delta hz x * D.delta hz y := by
  rw [delta,D.halfChar_add,chi_add,delta,delta]; ring

theorem delta_ne (t : Plane) : D.delta hz t ≠ 0 :=
  mul_ne_zero (D.halfChar_ne _ _) (chi_ne _ _ _ _)

theorem delta_lat (l : Lat) : D.delta hz (lat c l) = 1 := by
  rw [delta,D.halfChar_lat,chi_swap,inv_mul_cancel₀ (chi_ne _ _ _ _)]
theorem delta_rel {x y : Plane} (h : Rel c x y) : D.delta hz x = D.delta hz y := by
  obtain ⟨l,rfl⟩ := h
  rw [D.delta_add,D.delta_lat,mul_one]

theorem g_factor (x : Plane) :
    ∃ k : Res v, k ≠ 0 ∧ ∀ t, D.g t (x+z) = k * D.delta hz t * D.g t x := by
  obtain ⟨k,hk,h⟩ := D.th_factor hz
  refine ⟨_,mul_ne_zero hk (D.halfChar_ne hz x),fun t => ?_⟩
  rw [g,add_right_comm,h,D.halfChar_add,delta,g,chi_add']
  ring

#print axioms g_factor

end Normalized
end CDHDLog.HyperII.Series
