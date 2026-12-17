import ThetaKernel

/-! Passing from unitary translations to a holomorphic Fourier expansion. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

variable {p : ℕ} [Fact p.Prime] {a b : ℤ} (c : CMRoots p a b)

def sqExp (z : Plane) := Complex.exp
  ((π:ℂ)/2 * (z.1^2 / (scaleX c:ℂ) + z.2^2 / (scaleU c:ℂ)))

def twist (z : Plane) := sqExp c z / wt c z

@[simp] theorem sqExp_ne (z : Plane) : sqExp c z ≠ 0 := Complex.exp_ne_zero _
@[simp] theorem twist_ne (z : Plane) : twist c z ≠ 0 := div_ne_zero (sqExp_ne c z) (wt_ne c z)
@[simp] theorem twist_neg (z : Plane) : twist c (-z) = twist c z := by
  simp [twist,sqExp,wt,hermitian]
@[simp] theorem twist_zero : twist c 0 = 1 := by simp [twist,sqExp]

theorem twist_loc (q r : R2) :
    twist c (loc c (q,r)) = ray (lin c r (loc c (q,r))) := by
  let z := loc c (q,r)
  have he (w : ℂ) (t u : ℝ) :
      ((t:ℂ)+w*u) - conj ((t:ℂ)+w*u) = 2*w.im*Complex.I*u := by
    have hh := Complex.sub_conj w
    rw [Complex.ofReal_mul,Complex.ofReal_ofNat] at hh
    simp only [map_add,map_mul,Complex.conj_ofReal]
    linear_combination (u:ℂ) * hh
  have hx : z.1 - conj z.1 = 2*(c.x:ℂ).im*Complex.I*ev (left c) r := he _ _ _
  have hu : z.2 - conj z.2 = 2*(c.u:ℂ).im*Complex.I*ev (right c) r := he _ _ _
  have h₁ : (scaleX c:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (left_pos c).ne'
  have h₂ : (scaleU c:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (right_pos c).ne'
  have h₃ : (gap c:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (gap_pos c).ne'
  have H (w : ℂ) (t u : ℝ) (hw : w-conj w = 2*t*Complex.I*u)
      (k v : ℂ) (hk : k ≠ 0) (hv : v ≠ 0) (heq : k = t*v) :
      w^2/k - w*conj w/k = 2*Complex.I*u*w/v := by
    rw [← sub_div,sq,← mul_sub,hw]
    field_simp
    rw [heq]; ring
  change twist c z = ray (lin c r z)
  rw [twist,sqExp,wt,hermitian,← Complex.exp_sub,ray,lin]
  have H₁ := H _ _ _ hx _ _ h₁ h₃ (by simp [scaleX])
  have H₂ := H _ _ _ hu _ _ h₂ (neg_ne_zero.mpr h₃) (by simp [scaleU])
  congr 1
  linear_combination (π:ℂ)/2 * H₁ + (π:ℂ)/2 * H₂

@[simp] theorem twist_hor (q : R2) : twist c (hor c q) = 1 := by
  simpa [loc_def] using twist_loc c q 0

def raw (n : ℕ) (f : Plane → ℂ) (z : Plane) := f z / twist c z ^ n

variable {c} {f : Plane → ℂ} {n : ℕ}

theorem Hol.raw_diff (h : Hol c n f) : Differentiable ℂ (raw c n f) := by
  have hs : Differentiable ℂ (fun z => sqExp c z ^ n) := by unfold sqExp; fun_prop
  unfold Hol at h
  convert (h.mul (hs.inv (fun z => pow_ne_zero n (sqExp_ne c z)))) using 1
  funext x
  simp only [raw,twist,div_pow,Pi.mul_apply,Pi.inv_apply]; field_simp

theorem hol_of_raw (h : Differentiable ℂ (raw c n f)) : Hol c n f := by
  have hs : Differentiable ℂ (fun z => sqExp c z ^ n) := by unfold sqExp; fun_prop
  apply hol_of_eq (hs.mul h)
  intro x; simp only [Pi.mul_apply,raw,twist,div_pow]; field_simp

#print axioms twist_loc
end CDHDLog.HyperII.Series
