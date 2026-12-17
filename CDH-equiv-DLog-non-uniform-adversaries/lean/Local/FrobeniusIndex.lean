import Polarization

/-! The two integral Frobenius cokernels of the Deligne lattice.
Smith normal form computes their cardinalities. -/
noncomputable section
namespace CDHDLog.HyperII.Lattice
open Matrix Polynomial

abbrev Coker (m : M) := (Fin 4 → ℤ) ⧸ LinearMap.range (Matrix.toLin' m)

theorem index_det (m : M) (h : 0 < m.det) : (Nat.card (Coker m) : ℤ) = m.det := by
  let f := Matrix.toLin' m
  have hi : Function.Injective f := Matrix.mulVec_injective_of_det_ne_zero h.ne'
  have he := Submodule.natAbs_det_equiv f.range (LinearEquiv.ofInjective f hi)
  change (LinearMap.det (Matrix.toLin' m)).natAbs = Nat.card (Coker m) at he
  rw [← he,LinearMap.det_toLin',Int.natCast_natAbs,abs_of_pos h]

variable {p : ℕ} {a b : ℤ} {m : M}

theorem signs_positive (hp : 8100 < p) (hr : regular p a b) :
    0 < order p a b ∧ 0 < order p (-a) b := by
  obtain ⟨_,_,hl,_,hu,_,_⟩ := hr
  have hp' : (8100:ℝ) < p := by exact_mod_cast hp
  have hb : -(4*(p:ℝ)) ≤ b := by
    nlinarith [mul_nonneg (abs_nonneg (a:ℝ)) (Real.sqrt_nonneg p)]
  have h₁ : 2*(a:ℝ) ≤ p := by nlinarith
  have h₂ : -(p:ℝ) ≤ 2*(a:ℝ) := by nlinarith
  unfold order
  constructor
  · have h : 0 < ((p:ℝ)+1)^2 - (a:ℝ)*(p+1)+b := by
      nlinarith [mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (p:ℝ)+1)]
    exact_mod_cast h
  · have h : 0 < ((p:ℝ)+1)^2 - (-(a:ℝ))*(p+1)+b := by
      nlinarith [mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ (p:ℝ)+1)]
    exact_mod_cast h

theorem signs_det (h : m.charpoly = quartic p a b) :
    (1-m).det = order p a b ∧ (1+m).det = order p (-a) b := by
  constructor
  · have he := eval_charpoly m 1
    rw [h,at_one,map_one] at he
    exact he.symm
  · have he := eval_charpoly m (-1)
    rw [h,map_neg,map_one,show -(1:M)-m = -(1+m) by abel,det_neg] at he
    norm_num [quartic] at he
    rw [← he,order]
    ring

theorem signs_card (hp : 8100 < p) (hr : regular p a b) (h : m.charpoly = quartic p a b) :
    (Nat.card (Coker (1-m)) : ℤ) = order p a b ∧
    (Nat.card (Coker (1+m)) : ℤ) = order p (-a) b := by
  obtain ⟨h₁,h₂⟩ := signs_det h
  obtain ⟨ha,hb⟩ := signs_positive hp hr
  exact ⟨(index_det _ (h₁.symm ▸ ha)).trans h₁,(index_det _ (h₂.symm ▸ hb)).trans h₂⟩

#print axioms signs_card
end CDHDLog.HyperII.Lattice
