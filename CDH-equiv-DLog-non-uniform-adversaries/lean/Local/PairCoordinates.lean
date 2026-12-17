import QuinticLaw

/-! Explicit coordinates for reduced pairs of degrees zero, one and two.
Write the quadratic as (X−a)²−t and the linear polynomial as c+dX. -/
noncomputable section
namespace CDHDLog.PointCount
open Polynomial
variable {p : ℕ} [Fact p.Prime]

def quad (a t : ZMod p) := (X-C a)^2-C t
def lin (c d : ZMod p) := C c+C d*X

theorem quad_monic (a t : ZMod p) : (quad a t).Monic := by
  apply ((monic_X_sub_C a).pow 2).sub_of_left
  rw [degree_pow,degree_X_sub_C]; exact degree_C_le.trans_lt (by norm_num)

theorem quad_degree (a t : ZMod p) : (quad a t).natDegree = 2 := by
  rw [quad,natDegree_sub_eq_left_of_natDegree_lt,natDegree_pow,natDegree_X_sub_C]
  · norm_num

theorem lin_degree (c d : ZMod p) : (lin c d).degree ≤ 1 := by
  apply (degree_add_le ..).trans
  exact max_le (degree_C_le.trans (by decide)) (degree_C_mul_X_le _)

theorem lin_form (g : Pol p) (hg : g.degree ≤ 1) :
    g = lin (g.coeff 0) (g.coeff 1) := by
  have hn : g.natDegree ≤ 1 := natDegree_le_of_degree_le hg
  simpa [lin,Finset.sum_range_succ] using g.as_sum_range_C_mul_X_pow' (n:=2) (by omega)

theorem lin_inj {a b c d : ZMod p} (h : lin a b = lin c d) : a = c ∧ b = d := by
  have h₀ := congrArg (fun t => Polynomial.coeff t 0) h
  have h₁ := congrArg (fun t => Polynomial.coeff t 1) h
  simp [lin,coeff_C,coeff_X] at h₀ h₁
  exact ⟨h₀,h₁⟩

theorem quad_form (a t : ZMod p) : quad a t = lin (a^2-t) (-2*a) + X^2 := by
  simp [quad,lin,map_ofNat]
  ring

theorem two_ne (hp : 2 < p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have := congrArg ZMod.val h
  rw [ZMod.val_ofNat_of_lt hp,ZMod.val_zero] at this
  norm_num at this

theorem quad_inj (hp : 2 < p) {a b c d : ZMod p}
    (h : quad a b = quad c d) : a = c ∧ b = d := by
  rw [quad_form,quad_form] at h
  obtain ⟨he,hf⟩ := lin_inj (add_right_cancel h)
  have heq := mul_left_cancel₀ (neg_ne_zero.mpr (two_ne hp)) hf
  subst c
  exact ⟨rfl,sub_right_inj.mp he⟩

theorem monic_two (hp : 2 < p) {g : Pol p} (hm : g.Monic) (hg : g.natDegree = 2) :
    ∃ a t, g = quad a t := by
  let c := g.coeff 0
  let d := g.coeff 1
  have he : g = lin c d + X^2 := by
    have hh := hm.coeff_natDegree
    rw [hg] at hh
    simpa [lin,c,d,Finset.sum_range_succ,hh] using g.as_sum_range_C_mul_X_pow' (n:=3) (by omega)
  let a := -(d/2)
  refine ⟨a,a^2-c,?_⟩
  have h : -2*a = d := by unfold a; field_simp [two_ne hp]
  rw [quad_form,sub_sub_cancel,h,he]

theorem monic_one_form {g : Pol p} (hm : g.Monic) (hg : g.natDegree = 1) :
    ∃ a, g = X-C a := by
  have hh := hm.coeff_natDegree
  rw [hg] at hh
  refine ⟨-g.coeff 0,?_⟩
  simpa [Finset.sum_range_succ,hh,add_comm] using g.as_sum_range_C_mul_X_pow' (n:=2) (by omega)

#print axioms monic_two
end CDHDLog.PointCount
