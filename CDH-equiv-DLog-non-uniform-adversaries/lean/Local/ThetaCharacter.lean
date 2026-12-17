import ThetaGlobal

/-! Reduction of the period pairing by the angular component. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation ℂ Γ)
    {p : ℕ} [Fact p.Prime] {a b : ℤ} (c : CMRoots p a b)

theorem lead_pow {v : Valuation ℂ Γ} {x : ℂ} {r : Γ} (h : v x ≤ r) (n : ℕ) :
    lead v (r^n) (x^n) = (lead v r x)^n := by
  induction n with
  | zero => simp [lead]
  | succ n ih =>
    rw [pow_succ,pow_succ,pow_succ,lead_mul _ h,ih]
    rw [map_pow]; exact pow_le_pow_left₀ zero_le h _

theorem lead_scale {v : Valuation ℂ Γ} {x : ℂ} {r : Γ} (u : ℂ) (h : v x ≤ r) :
    lead v (v u * r) (u*x) = ac v u * lead v r x := by rw [lead_mul le_rfl h,lead_self]

@[simp] theorem ac_neg_one : ac v (-1) = -1 := by
  have he := lead_neg (v:=v) (x:=1) (r:=1) (by simp)
  simpa [lead] using he

def chi (x y : Plane) := ac v (phase (form c x y))
def sg (a : ℤ) (l : Lat) := ac v (sign a l)

@[simp] theorem chi_ne (x y : Plane) : chi v c x y ≠ 0 := by simp [chi]
@[simp] theorem sg_ne (a : ℤ) (l : Lat) : sg v a l ≠ 0 := by simp [sg]
@[simp] theorem sg_sq (a : ℤ) (l : Lat) : sg v a l ^ 2 = 1 := by
  rw [sg,← map_pow,sign_sq,map_one]
@[simp] theorem sg_zero (a : ℤ) : sg v a 0 = 1 := by simp [sg]
@[simp] theorem sg_neg (a : ℤ) (l : Lat) : sg v a (-l) = sg v a l := by simp [sg]
theorem sg_color (ha : Odd a) (l : Lat) :
    sg v a l = if color (parity l) = 0 then 1 else -1 := by
  rw [sg,sign_color ha]; split <;> simp
theorem sg_congr {l k : Lat} (h : parity l = parity k) :
    sg v a l = sg v a k := by rw [sg,sign_congr h]; rfl

@[simp] theorem chi_add (x y z : Plane) :
    chi v c (x+y) z = chi v c x z * chi v c y z := by simp [chi,phase_add]
@[simp] theorem chi_add' (x y z : Plane) :
    chi v c x (y+z) = chi v c x y * chi v c x z := by simp [chi,phase_add]
@[simp] theorem chi_neg (x y : Plane) :
    chi v c (-x) y = (chi v c x y)⁻¹ := by simp [chi,phase_neg]
@[simp] theorem chi_neg' (x y : Plane) :
    chi v c x (-y) = (chi v c x y)⁻¹ := by simp [chi,phase_neg]
@[simp] theorem chi_sub (x y z : Plane) :
    chi v c (x-y) z = chi v c x z / chi v c y z := by simp [chi,phase_sub]
@[simp] theorem chi_sub' (x y z : Plane) :
    chi v c x (y-z) = chi v c x y / chi v c x z := by simp [chi,phase_sub]
@[simp] theorem chi_self (x : Plane) : chi v c x x = 1 := by simp [chi]
@[simp] theorem chi_zero (x : Plane) : chi v c 0 x = 1 := by simp [chi]
@[simp] theorem chi_zero' (x : Plane) : chi v c x 0 = 1 := by simp [chi]

theorem chi_swap (x y : Plane) : chi v c x y = (chi v c y x)⁻¹ := by
  rw [chi,form_swap,phase_neg,map_inv₀]; rfl

theorem chi_nsmul (n : ℕ) (x y : Plane) : chi v c (n • x) y = chi v c x y ^ n := by
  rw [chi,form_nsmul,phase_nmul,map_pow]; rfl
theorem chi_nsmul' (n : ℕ) (x y : Plane) : chi v c x (n • y) = chi v c x y ^ n := by
  rw [chi,form_nsmul',phase_nmul,map_pow]; rfl

theorem chi_f (x y : Plane) : chi v c (frob c x) (frob c y) = chi v c x y ^ p := by
  rw [chi,form_f,phase_nmul,map_pow]; rfl

theorem sg_add (l m : Lat) :
    sg v a (l+m) = sg v a l * sg v a m * chi v c (lat c l) (lat c m) := by
  simp [sg,sign_add,chi,form_lat]

theorem chi_lat (l m : Lat) : chi v c (lat c l) (lat c m) =
    if alt (a:ZMod 2) (parity l) (parity m) = 0 then 1 else -1 := by
  rw [chi,form_lat,phase_alt]; split <;> simp

theorem chi_lat_sq (l m : Lat) : chi v c (lat c l) (lat c m)^2 = 1 := by
  rw [chi,form_lat,← map_pow,phase_int_sq,map_one]

#print axioms sg_add
end CDHDLog.HyperII.Series
