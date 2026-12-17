import ThetaPlane

/-! The exponential phases of the symplectic pairing. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

def ray (z : ℂ) := Complex.exp (z * (π * Complex.I))
def phase (t : ℝ) := ray t

@[simp] theorem ray_ne (z : ℂ) : ray z ≠ 0 := Complex.exp_ne_zero _
@[simp] theorem phase_ne (t : ℝ) : phase t ≠ 0 := ray_ne _
@[simp] theorem ray_zero : ray 0 = 1 := by simp [ray]
@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]
theorem ray_add (x y : ℂ) : ray (x+y) = ray x * ray y := by
  rw [ray,add_mul,Complex.exp_add]; rfl
theorem ray_sub (x y : ℂ) : ray (x-y) = ray x / ray y := by
  rw [ray,sub_mul,Complex.exp_sub]; rfl
theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by simp [phase,ray_add]
theorem phase_neg (x : ℝ) : phase (-x) = (phase x)⁻¹ := by simp [phase,ray,Complex.exp_neg]
theorem phase_sub (x y : ℝ) : phase (x-y) = phase x / phase y := by simp [phase,ray_sub]
theorem phase_nmul (n : ℕ) (x : ℝ) : phase (n*x) = phase x ^ n := by
  simp [phase,ray,mul_assoc,Complex.exp_nat_mul]
theorem phase_zmul (n : ℤ) (x : ℝ) : phase (n*x) = phase x ^ n := by
  simp [phase,ray,mul_assoc,Complex.exp_int_mul]
theorem phase_int (n : ℤ) : phase n = (-1 : ℂ)^n := by
  rw [← mul_one (n:ℝ),phase_zmul,phase,Complex.ofReal_one,ray,one_mul,Complex.exp_pi_mul_I]

@[simp] theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := by
  rw [phase,ray,← mul_assoc,← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I]

theorem phase_one_iff {t : ℝ} : phase t = 1 ↔ ∃ k : ℤ, t = 2*k := by
  rw [phase,ray,Complex.exp_eq_one_iff]
  have h : (π : ℂ) * Complex.I ≠ 0 := mul_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
  apply exists_congr
  intro k
  rw [show (k:ℂ) * (2 * π * Complex.I) = (2 * k)*(π*Complex.I) by ring,mul_left_inj' h]
  norm_cast

theorem phase_shift (x : ℝ) (k : ℤ) : phase (x+2*k) = phase x := by
  rw [phase_add,phase_one_iff.mpr ⟨k,rfl⟩,mul_one]

theorem phase_int_sq (n : ℤ) : phase n ^ 2 = 1 := by
  rw [← phase_nmul]; norm_num; exact phase_one_iff.mpr ⟨n,rfl⟩

theorem phase_int_congr {m n : ℤ} (h : (m:ZMod 2) = n) : phase m = phase n := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff m n 2).mp h)
  have he : n = m + 2*k := by omega
  rw [he]; push_cast; rw [phase_shift]

variable {p : ℕ} [Fact p.Prime] {a b : ℤ} (c : CMRoots p a b)

theorem form_swap (x y : Plane) : form c x y = -form c y x := by
  rw [form,form,← hermitian_star c x y,Complex.conj_im,neg_neg]

@[simp] theorem form_self (x : Plane) : form c x x = 0 := by
  linarith [form_swap c x x]
@[simp] theorem form_add (x y z : Plane) :
    form c (x+y) z = form c x z + form c y z := by simp [form,hermitian_add]
@[simp] theorem form_add' (x y z : Plane) :
    form c x (y+z) = form c x y + form c x z := by
  rw [form_swap,form_add,form_swap c y,form_swap c z]; ring
@[simp] theorem form_smul (t : ℝ) (x y : Plane) : form c (t • x) y = t * form c x y := by
  rw [form,← Complex.coe_smul,hermitian_linear,Complex.mul_im]; simp [form]
@[simp] theorem form_smul' (t : ℝ) (x y : Plane) : form c x (t • y) = t * form c x y := by
  rw [form_swap,form_smul,form_swap c y]; ring
@[simp] theorem form_zero (x : Plane) : form c 0 x = 0 := by simp [form,hermitian]
@[simp] theorem form_zero' (x : Plane) : form c x 0 = 0 := by simp [form,hermitian]
@[simp] theorem form_neg (x y : Plane) : form c (-x) y = -form c x y := by
  simpa using form_smul c (-1) x y
@[simp] theorem form_neg' (x y : Plane) : form c x (-y) = -form c x y := by
  simpa using form_smul' c (-1) x y
@[simp] theorem form_sub (x y z : Plane) :
    form c (x-y) z = form c x z - form c y z := by simp [sub_eq_add_neg]
@[simp] theorem form_sub' (x y z : Plane) :
    form c x (y-z) = form c x y - form c x z := by simp [sub_eq_add_neg]
@[simp] theorem form_nsmul (n : ℕ) (x y : Plane) :
    form c (n • x) y = n * form c x y := by rw [← Nat.cast_smul_eq_nsmul ℝ,form_smul]
@[simp] theorem form_nsmul' (n : ℕ) (x y : Plane) :
    form c x (n • y) = n * form c x y := by rw [← Nat.cast_smul_eq_nsmul ℝ,form_smul']

theorem form_f (x y : Plane) : form c (frob c x) (frob c y) = p * form c x y := by
  simp [form,similitude,Complex.mul_im]

theorem vf (x : Plane) : versch c (frob c x) = p • x := by
  have h := c.complex
  apply Prod.ext <;> simp [versch,frob,← mul_assoc,(mul_comm _ _).trans h.xy,(mul_comm _ _).trans h.uv,nsmul_eq_mul]

theorem fv (x : Plane) : frob c (versch c x) = p • x := by
  have h := c.complex
  apply Prod.ext <;> simp [versch,frob,← mul_assoc,h.xy,h.uv,nsmul_eq_mul]

theorem form_v (x y : Plane) : form c (versch c x) (versch c y) = p * form c x y := by
  apply mul_left_cancel₀ (show (p:ℝ) ≠ 0 by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rw [← form_f,fv,fv,form_nsmul,form_nsmul']

#print axioms form_f
end CDHDLog.HyperII.Series
