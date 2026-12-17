import BezoutCode

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5.1. Cantor composition before final degree reduction. Both Bézout
computations have a fixed fuel of three. Includes coincident inputs.
-/
noncomputable section
namespace CDHDLog.Machine.CantorCode
open Polynomial
variable {p : ℕ} [Fact p.Prime] {f : Pol p}

structure Data (p : ℕ) where
  d : Pol p
  r : Pol p
  s : Pol p
  t : Pol p

def prepare (u v w y : Pol p) : Data p :=
  let a := euclid 3 u w
  let b := euclid 3 a.d (v+y)
  ⟨b.d,b.r*a.r,b.r*a.s,b.s⟩

def Data.valid (z : Data p) (a b : Reduced f) :=
  z.d.Monic ∧ z.d ∣ a.u ∧ z.d ∣ b.u ∧ z.d ∣ a.v + b.v ∧
    z.d = z.r*a.u + z.s*b.u + z.t*(a.v+b.v)

theorem prepare_valid (a b : Reduced f) :
    (prepare a.u a.v b.u b.v).valid a b := by
  have ha : a.u.degree < (3 : ℕ) :=
    degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le a.small))
  have hb : b.u.degree < (3 : ℕ) :=
    degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le b.small))
  have hv := (degree_add_le a.v b.v).trans_lt
    (max_lt (a.lower.trans ha) (b.lower.trans hb))
  obtain ⟨hm,hx,hy,hz⟩ := euclid_valid 3 a.u b.u a.monic.ne_zero hb
  obtain ⟨hn,hd,ht,he⟩ := euclid_valid 3 _ (a.v+b.v) hm.ne_zero hv
  refine ⟨hn,hd.trans hx,hd.trans hy,ht,?_⟩
  simp only [prepare]
  calc
    _ = _ := he
    _ = _ := by
      conv_lhs => lhs; rhs; rw [hz]
      ring

def numerator (z : Data p) (f u v w y : Pol p) :=
  z.r*u*y + z.s*w*v + z.t*(v*y+f)

def U (z : Data p) (u w : Pol p) := (u*w)/z.d^2

def V (z : Data p) (f u v w y : Pol p) :=
  (numerator z f u v w y / z.d) % U z u w

variable {a b : Reduced f} {z : Data p}

/-- Exact divisibility of the numerator before taking its remainder. -/
theorem numerator_dvd (hz : z.valid a b) :
    z.d ∣ numerator z f a.u a.v b.u b.v := by
  obtain ⟨_,ha,hb,hv,_⟩ := hz
  have h₁ := ha.trans a.divisor
  have h₂ : z.d ∣ a.v*b.v+f := by
    have hh := dvd_add (dvd_mul_of_dvd_right hv a.v) h₁
    convert hh using 1
    ring
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha _) _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb _) _)) (dvd_mul_of_dvd_right h₂ _)

/-- The quadratic identity behind Cantor composition. -/
theorem numerator_square (hz : z.valid a b) :
    a.u * b.u ∣ z.d^2*f - numerator z f a.u a.v b.u b.v ^2 := by
  obtain ⟨h,hh⟩ := a.divisor
  obtain ⟨k,hk⟩ := b.divisor
  refine ⟨z.r^2*a.u*k + z.s^2*b.u*h - z.t^2*h*k + 2*z.r*z.s*(f-a.v*b.v)
    + 2*z.r*z.t*a.v*k + 2*z.s*z.t*b.v*h,?_⟩
  rw [hz.2.2.2.2,numerator]
  linear_combination
    (z.s^2*b.u^2 - z.t^2*(f-b.v^2) + 2*z.s*z.t*b.u*b.v)*hh +
    (z.r^2*a.u^2 - z.t^2*(a.u*h) + 2*z.r*z.t*a.u*a.v)*hk

theorem U_monic (hz : z.valid a b) : (U z a.u b.u).Monic := by
  have h : z.d^2 ∣ a.u*b.u := by rw [sq]; exact mul_dvd_mul hz.2.1 hz.2.2.1
  apply (hz.1.pow 2).of_mul_monic_left
  rw [U,EuclideanDomain.mul_div_cancel' (pow_ne_zero 2 hz.1.ne_zero) h]
  exact a.monic.mul b.monic

theorem mod_divisor {u v : Pol p} (h : u ∣ f - v^2) : u ∣ f - (v%u)^2 := by
  rw [EuclideanDomain.mod_eq_sub_mul_div]
  obtain ⟨w,hw⟩ := h
  refine ⟨w + 2*v*(v/u) - u*(v/u)^2,?_⟩
  linear_combination hw

theorem V_correct (hz : z.valid a b) :
    U z a.u b.u ∣ f - V z f a.u a.v b.u b.v ^2 := by
  apply mod_divisor
  have h := numerator_square hz
  have hd := EuclideanDomain.mul_div_cancel' hz.1.ne_zero (numerator_dvd hz)
  have hv : z.d^2 ∣ a.u*b.u := by rw [sq]; exact mul_dvd_mul hz.2.1 hz.2.2.1
  have hd' := EuclideanDomain.mul_div_cancel' (pow_ne_zero 2 hz.1.ne_zero) hv
  apply (mul_dvd_mul_iff_left (pow_ne_zero 2 hz.1.ne_zero)).mp
  rw [U,hd',mul_sub,← mul_pow,hd]
  exact h

#print axioms V_correct
end CDHDLog.Machine.CantorCode
