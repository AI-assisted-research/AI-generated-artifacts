import ThetaLevel

/-! Half-period translates with their exact signs. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

def half (z : Plane) := (1/2:ℝ) • z
@[simp] theorem half_zero : half 0 = 0 := by simp [half]
@[simp] theorem half_add (x y : Plane) : half (x+y) = half x + half y := by simp [half,smul_add]
@[simp] theorem half_neg (x : Plane) : half (-x) = -half x := by simp [half]
@[simp] theorem half_double (x : Plane) : half (2 • x) = x := by
  rw [half,two_smul]; module
@[simp] theorem double_half (x : Plane) : 2 • half x = x := by
  rw [half,two_smul]; module
@[simp] theorem half_plus (x : Plane) : half x + half x = x := by rw [← two_smul ℕ,double_half]
@[simp] theorem half_half (x : Plane) : half (half x) = (1/4:ℝ) • x := by
  rw [half,half,smul_smul]; norm_num

variable {p : ℕ} [Fact p.Prime] {a b : ℤ} (c : CMRoots p a b)

def mid (l : Lat) := half (lat c l)
def node (u : T2) := mid c (lift2 u)
def shifted (l : Lat) (f : Plane → ℂ) := move c 1 (mid c l) f

@[simp] theorem mid_zero : mid c 0 = 0 := by simp [mid]
@[simp] theorem mid_add (l m : Lat) : mid c (l+m) = mid c l + mid c m := by simp [mid]
@[simp] theorem mid_neg (l : Lat) : mid c (-l) = -mid c l := by simp [mid]
@[simp] theorem mid_double (l : Lat) : mid c (2 • l) = lat c l := by
  rw [mid,map_nsmul,half_double]
@[simp] theorem double_mid (l : Lat) : 2 • mid c l = lat c l := double_half _
@[simp] theorem mid_plus (l : Lat) : mid c l + mid c l = lat c l := half_plus _
@[simp] theorem node_zero : node c 0 = 0 := by simp [node]
@[simp] theorem shift_zero (f : Plane → ℂ) : shifted c 0 f = f := by simp [shifted]

theorem half_diff : Differentiable ℂ half := by
  unfold half; simp only [← Complex.coe_smul]; fun_prop

theorem form_half (x y : Plane) : form c (half x) y = form c x y / 2 := by
  rw [half,form_smul]; ring
theorem form_half' (x y : Plane) : form c x (half y) = form c x y / 2 := by
  rw [half,form_smul']; ring

theorem wt_half (x : Plane) : wt c (half x)^4 = wt c x := by
  rw [half,← Complex.coe_smul,wt,wt,← Complex.exp_nat_mul,hermitian_linear,
    ← hermitian_star c (_ • x) x,hermitian_linear,map_mul,hermitian_star,Complex.conj_ofReal]
  congr 1; push_cast; ring

variable {c} {f : Plane → ℂ}

theorem Level.half_parity (h : Level c 1 f) (ho : ∀ z, f (-z) = -f z)
    (l : Lat) (z : Plane) : shifted c l f (-z) = -sign a l * shifted c l f z := by
  have he : -z+mid c l = -(z+mid c l)+lat c l := by
    conv_rhs => rhs; rw [← mid_plus c l]
    abel
  have ht : phase (form c (mid c l) (-z)) * phase (form c (-(z+mid c l)) (lat c l)) =
      phase (form c (mid c l) z) := by
    rw [← phase_add,← mid_plus c l,form_neg',form_neg,form_add,form_add',form_add',
      form_self,form_swap c z]
    congr 1; ring
  simp only [shifted,move,pow_one,he,h.period,ho]
  rw [← ht]
  ring

theorem Level.shift_period (h : Level c 1 f) (l k : Lat) :
    shifted c (l+2 • k) f =
    fun z => (phase (form c (mid c l) (lat c k)) * sign a k) * shifted c l f z := by
  funext z
  simp only [shifted,move,pow_one,mid_add,mid_double,← add_assoc z,h.period,
    form_add,phase_add,form_swap c (lat c k) z,phase_neg]
  field_simp

theorem Level.shift_congr (h : Level c 1 f) {l m : Lat} (he : parity l = parity m) :
    ∃ r : ℂ, r^4 = 1 ∧ shifted c l f = fun z => r * shifted c m f z := by
  obtain ⟨k,rfl⟩ := same_parity.mp he
  refine ⟨_,?_,h.shift_period m k⟩
  rw [mul_pow,show 4 = 2*2 from rfl,pow_mul,pow_mul,sign_sq,one_pow,mul_one,
    ← phase_nmul,← form_nsmul,double_mid,form_lat,phase_int_sq]

#print axioms Level.half_parity
end CDHDLog.HyperII.Series
