import ThetaFrame

/-! Fourier characters of the half-period group over the residue field. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation ℂ Γ)

def eta (u t : T2) : Res v := if alt 1 u t = 0 then 1 else -1
def paritySign (u : T2) : Res v := if color u = 0 then 1 else -1

@[simp] theorem eta_ne (u t : T2) : eta v u t ≠ 0 := by unfold eta; split <;> simp
@[simp] theorem eta_sq (u t : T2) : eta v u t ^ 2 = 1 := by unfold eta; split <;> simp
@[simp] theorem paritySign_sq (u : T2) : paritySign v u ^ 2 = 1 := by
  unfold paritySign; split <;> simp
@[simp] theorem paritySign_ne (u : T2) : paritySign v u ≠ 0 := by
  unfold paritySign; split <;> simp

theorem eta_swap (u t : T2) : eta v u t = eta v t u := by simp [eta,alt_flip _ u t]
@[simp] theorem eta_add (u w t : T2) :
    eta v (u+w) t = eta v u t * eta v w t := by
  simp only [eta,alt_add]
  generalize alt 1 u t = i
  generalize alt 1 w t = j
  have H : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  rcases H i with rfl|rfl <;> rcases H j with rfl|rfl <;> simp [CharTwo.add_self_eq_zero]

@[simp] theorem eta_add' (u w t : T2) :
    eta v u (w+t) = eta v u w * eta v u t := by
  rw [eta_swap,eta_add,eta_swap v w,eta_swap v t]

@[simp] theorem eta_zero (u : T2) : eta v 0 u = 1 := by simp [eta,alt]

theorem eta_sum (u : T2) :
    ∑ t, eta v u t = if u = 0 then 16 else 0 := by
  have hh := sum_alt 1 u
  have he (t : T2) :
      red v (phase (alt 1 (lift2 u) (lift2 t) : ℤ)) = eta v u t := by
    have hu := val_phase v one_ne_zero (show ((1:ℕ):ℝ) * (alt 1 (lift2 u) (lift2 t) : ℤ) =
      (alt 1 (lift2 u) (lift2 t) : ℤ) by simp)
    rw [red,lead_eq hu,phase_alt,eta,parity_lift,parity_lift,Int.cast_one]
    split <;> simp
  simp_rw [← he]
  unfold red
  rw [← reduce_sum (by
    intro t _
    exact (pow_unit v (by decide : 2 ≠ 0) (phase_int_sq _)).le),hh]
  split
  · simpa [red] using red_nat v 16
  · simp

theorem eta_orthogonal (u t : T2) :
    ∑ w, eta v u w * eta v t w = if u = t then 16 else 0 := by
  simp only [← eta_add,eta_sum,add_eq_zero_iff_eq_neg,show -t = t from CharTwo.neg_eq t]

theorem parity_sign {a : ℤ} (ha : Odd a) (l : Lat) :
    sg v a l = paritySign v (parity l) := sg_color v ha l

variable {p : ℕ} [Fact p.Prime] {a b : ℤ} (c : CMRoots p a b)

theorem chi_eta (ha : Odd a) (l m : Lat) :
    chi v c (lat c l) (lat c m) = eta v (parity l) (parity m) := by
  rw [chi_lat,ha.intCast_zmod_two]; rfl

include c in
theorem paritySign_add (ha : Odd a) (u w : T2) :
    paritySign v (u+w) = paritySign v u * paritySign v w * eta v u w := by
  have h := sg_add v c (lift2 u) (lift2 w)
  simpa only [parity_sign v ha,map_add,parity_lift,chi_eta v c ha] using h

#print axioms eta_sum
end CDHDLog.HyperII.Series
