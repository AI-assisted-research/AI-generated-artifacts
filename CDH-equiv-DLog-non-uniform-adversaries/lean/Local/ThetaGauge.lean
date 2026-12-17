import ThetaSign

/-! The holomorphic gauge and the unitary gauge on the CM plane.
Translations are written in the latter so every multiplier at torsion
points is a root of unity. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

variable {p : ℕ} [Fact p.Prime] {a b : ℤ} (c : CMRoots p a b)

def wt (x : Plane) := Complex.exp (π/2 * hermitian c x x)

def Hol (n : ℕ) (f : Plane → ℂ) :=
  Differentiable ℂ (fun x => wt c x ^ n * f x)

def move (n : ℕ) (t : Plane) (f : Plane → ℂ) (z : Plane) :=
  phase (form c t z) ^ n * f (z+t)

structure Level (n : ℕ) (f : Plane → ℂ) : Prop where
  hol : Hol c n f
  period : ∀ (z : Plane) (l : Lat),
    f (z + lat c l) = (phase (form c z (lat c l)) * sign a l)^n * f z

@[simp] theorem wt_ne (x : Plane) : wt c x ≠ 0 := Complex.exp_ne_zero _
@[simp] theorem wt_zero : wt c 0 = 1 := by simp [wt,hermitian]
theorem wt_norm (x : Plane) : ‖wt c x‖ = Real.exp (π/2 * (hermitian c x x).re) := by
  simp [wt,Complex.norm_exp,Complex.mul_re]

theorem hermitian_add' (x y z : Plane) :
    hermitian c x (y+z) = hermitian c x y + hermitian c x z := by
  rw [← hermitian_star c (y+z),hermitian_add,map_add,hermitian_star,hermitian_star]

theorem wt_move (x t : Plane) :
    wt c x * phase (form c t x) =
      wt c (x+t) * Complex.exp (-(π:ℂ) * (hermitian c x t + hermitian c t t / 2)) := by
  have he := Complex.sub_conj (hermitian c t x)
  rw [hermitian_star,Complex.ofReal_mul,Complex.ofReal_ofNat] at he
  rw [wt,wt,phase,ray,form,← Complex.exp_add,← Complex.exp_add,
    hermitian_add,hermitian_add',hermitian_add']
  congr 1
  linear_combination (π:ℂ)/2 * ( -he )

theorem wt_f (x : Plane) : wt c (frob c x) = wt c x ^ p := by
  rw [wt,wt,similitude,mul_left_comm,Complex.exp_nat_mul]

theorem wt_v (x : Plane) : wt c (versch c x) = wt c x ^ p := by
  have h : hermitian c (versch c x) (versch c x) = p * hermitian c x x := by
    rw [← adjoint,fv,← Nat.cast_smul_eq_nsmul ℂ,hermitian_linear]
  rw [wt,wt,h,mul_left_comm,Complex.exp_nat_mul]

@[simp] theorem move_zero (n : ℕ) (f : Plane → ℂ) : move c n 0 f = f := by
  funext z; simp [move]

theorem move_move (n : ℕ) (t u : Plane) (f : Plane → ℂ) (x : Plane) :
    move c n t (move c n u f) x =
      phase (form c u t)^n * move c n (t+u) f x := by
  simp only [move,form_add',form_add,phase_add,mul_pow,add_assoc]
  ring

theorem move_swap (n : ℕ) (t u : Plane) (f : Plane → ℂ) (x : Plane) :
    move c n t (move c n u f) x =
      phase (form c u t)^(2*n) * move c n u (move c n t f) x := by
  rw [move_move,move_move,form_swap c t u,phase_neg,add_comm t u,pow_mul',sq,inv_pow]
  field_simp

variable {c} {f g : Plane → ℂ} {m n : ℕ}

theorem Hol.cont (h : Hol c n f) : Continuous f := by
  have hw : Continuous (wt c) := by unfold wt hermitian; fun_prop
  have h' := (Differentiable.continuous h).div (hw.pow n) (fun x => pow_ne_zero _ (wt_ne c x))
  exact h'.congr (by intro x; simp [mul_div_cancel_left₀])

theorem hol_of_eq {u : Plane → ℂ} (h : Differentiable ℂ u)
    (he : ∀ x, wt c x ^ n * f x = u x) : Hol c n f := by
  unfold Hol; rwa [funext he]

theorem Hol.translate (h : Hol c n f) (t : Plane) : Hol c n (move c n t f) := by
  have h₁ := (show Differentiable ℂ _ from h).comp (differentiable_id.add_const t)
  have h₂ : Differentiable ℂ (fun x => Complex.exp
      (-(π:ℂ) * (hermitian c x t + hermitian c t t / 2)) ^ n) := by
    unfold hermitian
    fun_prop
  apply hol_of_eq (h₁.mul h₂)
  intro x
  simp only [Pi.mul_apply,move,Function.comp_apply,id_eq]
  rw [← mul_assoc,← mul_pow,wt_move,mul_pow]
  ring

theorem Hol.mul (hf : Hol c n f) (hg : Hol c m g) : Hol c (n+m) (fun x => f x * g x) := by
  apply hol_of_eq (Differentiable.mul hf hg)
  intro x; simp only [pow_add,Pi.mul_apply]; ring

theorem Hol.pow (hf : Hol c n f) (k : ℕ) : Hol c (n*k) (fun x => f x ^ k) := by
  apply hol_of_eq (Differentiable.pow hf k)
  intro x; simp [pow_mul,mul_pow]

theorem Hol.const_mul (h : Hol c n f) (u : ℂ) : Hol c n (fun x => u * f x) := by
  apply hol_of_eq (Differentiable.const_mul h u)
  intro x; ring

theorem Hol.sum {ι : Type} {s : Finset ι} {g : ι → Plane → ℂ}
    (h : ∀ i ∈ s, Hol c n (g i)) : Hol c n (fun x => ∑ i ∈ s, g i x) := by
  unfold Hol
  simp only [Finset.mul_sum]
  exact Differentiable.fun_sum h

#print axioms Hol.translate
end CDHDLog.HyperII.Series
