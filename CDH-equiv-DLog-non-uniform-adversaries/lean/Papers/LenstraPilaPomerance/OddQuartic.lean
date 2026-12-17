import WeilQuartic

/-! The odd orders required in the reduction simplify HyperII, Proposition
2.4(b). Both discriminants are 5 modulo 8, eliminating the square exceptions.
A shifted interval for b suffices since only existence is required. -/
noncomputable section
namespace CDHDLog.HyperII

theorem odd_nonsquare {x y : ℤ} (hx : Odd x) (hy : Odd y) :
    ¬ IsSquare (x^2-4*y) := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  rintro ⟨k,hk⟩
  have hh : ∀ a b c : ZMod 8, (2*a+1)^2-4*(2*b+1) ≠ c*c := by decide
  apply hh i j k
  exact_mod_cast congrArg (fun t : ℤ => (t : ZMod 8)) hk

theorem coefficients (p m : ℕ) (hm : Odd m) :
    ∃ a b : ℤ, Odd a ∧ Odd b ∧ -2*(p:ℤ)-1 ≤ b ∧ b ≤ 0 ∧ order p a b = m := by
  let w : ℤ := p+1
  let z : ℤ := w^2-(m:ℤ)-w
  let a := 2*(z/(2*w))+1
  let b := -(z%(2*w))
  have hw : 0 < 2*w := by unfold w; omega
  have he : order p a b = (m:ℤ) := by
    change w^2-a*w+b = _
    dsimp only [a,b]
    have hh := Int.emod_add_mul_ediv z (2*w)
    unfold z at *
    linear_combination -hh
  have h₁ := Int.emod_nonneg z hw.ne'
  have h₂ := Int.emod_lt_of_pos z hw
  refine ⟨a,b,⟨_,rfl⟩,?_,by unfold b w at *; omega,by unfold b; omega,he⟩
  have hm' : Odd (m:ℤ) := by exact_mod_cast hm
  obtain ⟨u,hu⟩ := hm'
  have hx : Even (w*(w-1)) := by
    rcases Int.even_or_odd w with h|h
    · exact h.mul_right _
    · exact Even.mul_left (by obtain ⟨t,ht⟩ := h; exact ⟨t,by omega⟩) _
  obtain ⟨v,hv⟩ := hx
  change w^2-a*w+b = _ at he
  refine ⟨u-v+z/(2*w)*w,?_⟩
  unfold a at he
  linear_combination he+hu-hv

theorem trace_bound (p m : ℕ) (hp : 8100 < p) (hm : (m:ℝ) ∈ interval ((p:ℝ)^2))
    {a b : ℤ} (hl : -2*(p:ℤ)-1 ≤ b) (hu : b ≤ 0) (he : order p a b = m) :
    |(a:ℝ)| ≤ 3*Real.sqrt p/4 := by
  have hx : (8100:ℝ) < p := by exact_mod_cast hp
  have hs : 90 ≤ Real.sqrt p := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ p by positivity),Real.sqrt_nonneg p]
  have hw : ((p:ℝ)^2)^(3/4:ℝ) = p*Real.sqrt p := by
    rw [← Real.rpow_natCast_mul (by positivity),Real.sqrt_eq_rpow]
    norm_num
    rw [show (3:ℝ)/2 = 1+1/2 by norm_num,Real.rpow_add (by linarith : (0:ℝ)<p),
      Real.rpow_one]
  have hl' : -2*(p:ℝ)-1 ≤ b := by exact_mod_cast hl
  have hu' : (b:ℝ) ≤ 0 := by exact_mod_cast hu
  have he' : ((p:ℝ)+1)^2-(a:ℝ)*(p+1)+(b:ℝ) = m := by exact_mod_cast he
  rw [interval,Set.mem_Icc,hw] at hm
  have hz : (90:ℝ)*p ≤ p*Real.sqrt p := by nlinarith
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (p:ℝ)+1)).mp
  rw [← abs_of_pos (by positivity : 0 < (p:ℝ)+1)] -- restore the product on the left
  rw [← abs_mul,abs_le,abs_of_pos (by positivity : 0 < (p:ℝ)+1)]
  constructor <;> nlinarith [hm.1,hm.2]

#print axioms coefficients
end CDHDLog.HyperII
