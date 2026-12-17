import ThetaComplete
import ThetaTransfer

/-! The vertical coefficient of the trace determines the scalar, including
the p² factor from the number of translates. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

open MeasureTheory
variable {p : ℕ} [Fact p.Prime] {a b : ℤ} (c : CMRoots p a b)

theorem form_vert (q r : R2) : form c (vert c q) (vert c r) = 0 := by
  simpa [loc_def,alt] using form_loc c (0,q) (0,r)

theorem charAt_add (a : ℤ) (n : ℕ) (r s : R2) :
    charAt a n (r+s) = charAt a n r * charAt a n s := by
  rw [charAt,pair_add',mul_add,phase_add]; rfl

theorem charAt_step (a : ℤ) (k : Z) :
    charAt a p ((2/(p:ℝ)) • castZ k) = 1 := by
  rw [charAt,pair_smul',pair_d_cast,phase_one_iff]
  have h := p_real (p:=p)
  refine ⟨-pair a d k,?_⟩
  push_cast; field_simp

theorem vert_cont : Continuous (vert c) :=
  (frob c).continuous_of_finiteDimensional.comp (hor c).continuous_of_finiteDimensional

variable {c} {f : Plane → ℂ}

theorem vertical_cont (hf : Level c p f) :
    Continuous (fun q => charAt a p q * f (vert c q)) :=
  Continuous.mul (by unfold charAt phase ray pair; fun_prop) (hf.hol.cont.comp (vert_cont c))

theorem Level.mean_step (hf : Level c p f) (k : Z) :
    verticalMean p c (move c p (stepV c k) f) = verticalMean p c f := by
  have he (r : R2) (l : Z) :
      charAt a p (r+castZ l) * f (vert c (r+castZ l)) = charAt a p r * f (vert c r) := by
    rw [charAt_add,vert_add,vert_lat,hf.period,← vert_lat,form_vert,phase_zero,one_mul]
    have hx : charAt a p (castZ l) = (sign a (verL l)^p)⁻¹ := by
      rw [charAt,pair_d_cast,neg_mul,phase_neg,phase_nmul]
      simp [sign,refinement,verL]
    rw [hx]; field_simp
  have hh := avg_shift (vertical_cont hf) he ((2/(p:ℝ)) • castZ k)
  simp_rw [charAt_add,charAt_step,mul_one,vert_add] at hh
  have h : stepV c k = vert c ((2/(p:ℝ)) • castZ k) := by rw [vert_smul]; rfl
  simp only [verticalMean,move,h,form_vert,phase_zero,one_pow,one_mul]
  exact hh

theorem theta_trace_value [NeZero b.natAbs] (hp : Odd p) (ha : Odd a)
    (hb : Odd b) (hu : (b:ZMod p) ≠ 0) {r : ℂ}
    (h : ∀ z, ∑ i, orbit c (theta c) i z = r * theta c (versch c z)) :
    r * term c 0 0 = (p:ℂ)^2 * (gauss p a b * ∫ q, arch c q) := by
  have hf := theta_level c
  have he : verticalMean p c (fun x => theta c (versch c x)) = term c 0 0 := by
    simp only [verticalMean,vert_v]
    exact theta_average c p (Fact.out : p.Prime).pos
  have hi (i : Grid p) : verticalMean p c (orbit c (theta c) i) =
      gauss p a b * ∫ q, arch c q :=
    ((hf.pullF hp ha hb).mean_step (rep i)).trans (mean_frob c hp ha (cyc_nonzero hu))
  have hs : ∑ i, verticalMean p c (orbit c (theta c) i) = r * term c 0 0 := by
    rw [← he]
    unfold verticalMean avg
    rw [← integral_finsetSum (f := fun i q => charAt a p q * orbit c (theta c) i (vert c q))
      _ (fun i _ => box_int (vertical_cont (hf.orbit_level hp ha hb i)))]
    simp_rw [← Finset.mul_sum,h,mul_left_comm (charAt a p _) r,integral_const_mul]
  rw [← hs]
  simp [hi,nsmul_eq_mul,sq]

#print axioms theta_trace_value
theorem theta_trace_sq [NeZero b.natAbs] (hp : Odd p) (ha : Odd a)
    (hb : Odd b) (hu : (b:ZMod p) ≠ 0) {r : ℂ}
    (h : ∀ z, ∑ i, orbit c (theta c) i z = r * theta c (versch c z)) :
    r^2 * (b:ℂ) = (conj (c.x:ℂ)*conj (c.u:ℂ))^2 *
      gauss p a b ^ 2 * phase ((adjust p a b : ℝ)/2) := by
  have he := congrArg (fun z : ℂ => z^2) (theta_trace_value hp ha hb hu h)
  rw [mul_pow,mul_pow,mul_pow (gauss _ _ _),arch_sq c (cyc_nonzero hu)] at he
  have hx : (c.x:ℂ) ≠ 0 := fun hh => by have ht := c.upper; simp [hh] at ht
  have hy : (c.u:ℂ) ≠ 0 := fun hh => by have ht := c.lower; simp [hh] at ht
  have ht := term_ne c 0 0
  have hk : (b:ℂ) ≠ 0 := by exact_mod_cast cyc_nonzero hu
  have hxy : (p:ℂ)^2 = ((c.x:ℂ)*c.u)*(conj (c.x:ℂ)*conj (c.u:ℂ)) := by
    rw [mul_mul_mul_comm,c.complex.xy,c.complex.uv,sq]
  rw [hxy] at he
  field_simp at he
  linear_combination he

#print axioms theta_trace_sq

end CDHDLog.HyperII.Series
