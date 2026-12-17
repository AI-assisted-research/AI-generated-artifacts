import ThetaDecay
import ThetaDimension

/-! The odd theta section for the prescribed lattice. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

variable {p : ℕ} [Fact p.Prime] {a b : ℤ} (c : CMRoots p a b)

def harm (r : R2) (z : Plane) :=
  ray (tau c r r + 2*lin c r z + Complex.ofReal (pair (a:ℝ) d r))

def term (m : Z) := harm c (mode 1 m)

def theta (z : Plane) := twist c z * ∑' m, term c m z

theorem ray_norm (u : ℂ) : ‖ray u‖ = Real.exp (-π*u.im) := by
  simp [ray,Complex.norm_exp,Complex.mul_re,Complex.mul_im]; ring_nf

theorem harm_norm (r : R2) (z : Plane) :
    ‖harm c r z‖ = Real.exp (-π * ((tau c r r).im + 2*(lin c r z).im)) := by
  simp [harm,ray_norm,Complex.mul_im]

theorem term_normal : Normal (term c) := by
  intro R
  obtain ⟨B,hB⟩ := decay c R
  refine ⟨_,grid_bound (B+2*‖eps‖),fun m z hz => ?_⟩
  rw [term,mode_one,harm_norm,Real.exp_le_exp]
  refine (hB _ _ hz).trans ?_
  have h := norm_le_norm_add_norm_sub (-eps) (castZ m)
  rw [norm_neg,neg_sub_left,norm_neg] at h
  linarith [cast_norm m]

theorem term_diff (m : Z) : Differentiable ℂ (term c m) := by
  unfold term harm ray lin; fun_prop

theorem theta_raw : raw c 1 (theta c) = fun z => ∑' m, term c m z := by
  funext z; simp [raw,theta,mul_div_cancel_left₀]

theorem harm_hor (r q : R2) (z : Plane) :
    harm c r (z+hor c q) = phase (2*pair (a:ℝ) r q) * harm c r z := by
  rw [phase,harm,harm,← ray_add]; congr 1; simp; ring

theorem harm_vert (r k : R2) (z : Plane) :
    harm c r (z+vert c k) =
    (phase (-pair (a:ℝ) d k) * ray (-tau c k k - 2*lin c k z)) * harm c (r+k) z := by
  rw [phase,harm,harm,← ray_add,← ray_add]; congr 1
  simp [tau_swap c k r]; ring

theorem term_period (l k m : Z) (z : Plane) :
    term c m (z+lat c (l,k)) = mult c l k z * term c (m+k) z := by
  rw [lat_def,add_comm (hor c _),← add_assoc,term,harm_hor,mode_char,pow_one,
    harm_vert,pair_d_cast,phase_neg,term,mult]
  have he : mode 1 (m+k) = mode 1 m + castZ k := by simpa using mode_shift 1 m k
  rw [he,pair_add',Int.cast_add,phase_add]
  have hp := phase_int_sq (pair a d k)
  have heq : (phase (pair a d k : ℤ))⁻¹ = phase (pair a d k : ℤ) := by
    apply inv_eq_of_mul_eq_one_right; rwa [← sq]
  rw [heq]; ring

theorem theta_level : Level c 1 (theta c) := by
  rw [raw_period_iff,theta_raw]
  refine ⟨(term_normal c).diff (term_diff c),fun z l k => ?_⟩
  simp_rw [term_period,pow_one]
  rw [tsum_mul_left]
  congr 1; exact (Equiv.addRight k).tsum_eq (fun m => term c m z)

theorem harm_neg (r : R2) (z : Plane) :
    harm c (-r) (-z) = (phase (2*pair (a:ℝ) r d))⁻¹ * harm c r z := by
  rw [harm,harm,← phase_neg,phase,← ray_add,pair_swap (a:ℝ) r d]
  congr 1; simp; ring

theorem theta_odd (ha : Odd a) (z : Plane) : theta c (-z) = -theta c z := by
  let e : Equiv.Perm Z := (Equiv.neg Z).trans (Equiv.addRight (-d))
  have he (m : Z) : mode 1 (e m) = -mode 1 m := by
    change mode 1 (-m + -d) = _
    simp only [mode_one,map_add,map_neg,cast_d,eps]; module
  have ht (m : Z) : term c (e m) (-z) = -term c m z := by
    rw [term,he,harm_neg,← cast_d,mode_char,pow_one,phase_int,
      show pair a d d = a by simp [pair,d],ha.neg_one_zpow]
    simp [term]
  rw [theta,theta,twist_neg,← e.tsum_eq (fun m => term c m (-z))]
  simp_rw [ht,tsum_neg,mul_neg]

#print axioms theta_level
#print axioms theta_odd
end CDHDLog.HyperII.Series
