import ThetaPhase

/-! A Fourier test on the real two-torus and displacement of a holomorphic contour. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

open MeasureTheory Set

theorem mean_shift {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hp : Function.Periodic g 1) (z : ℂ) :
    (∫ x : ℝ in 0..1, g (z+x)) = ∫ x : ℝ in 0..1, g x := by
  obtain ⟨G,hG⟩ := hg.isExactOn_univ
  have der (w : ℂ) : HasDerivAt (fun u => G (u+1) - G u) 0 w := by
    have hh := ((hG (w+1) trivial).comp_add_const w 1).sub (hG w trivial)
    rwa [hp w,sub_self] at hh
  have he (w : ℂ) : (∫ x : ℝ in 0..1, g (w+x)) = G (w+1) - G w := by
    have ht : Continuous (fun x : ℝ => g (w+x)) := hg.continuous.comp (by fun_prop)
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => G (w+x))
      (fun x _ => ((hG (w+x) trivial).comp_const_add w x).comp_ofReal)
      (ht.intervalIntegrable 0 1)
  rw [he z,is_const_of_deriv_eq_zero (fun x => (der x).differentiableAt)
    (fun x => (der x).deriv) z 0,← he 0]
  simp

def wave (n : ℤ) (x : ℝ) := phase (-2*n*x)

theorem one_unique {f : ℝ → ℂ} (hc : Continuous f) (hp : Function.Periodic f 1)
    (hz : ∀ n : ℤ, (∫ x : ℝ in 0..1, wave n x * f x) = 0)
    (x : ℝ) : f x = 0 := by
  let : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
  let g : C(AddCircle (1:ℝ),ℂ) := ⟨hp.lift, by
    apply (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1:ℝ))).continuous_iff.mpr
    exact hc⟩
  have eg (y : ℝ) : g (y : AddCircle (1:ℝ)) = f y := hp.lift_coe y
  have hw (n : ℤ) (y : ℝ) : fourier (-n) (y : AddCircle (1:ℝ)) = wave n y := by
    rw [fourier_coe_apply,wave,phase,ray]
    congr 1; push_cast; ring
  have ez : fourierCoeff g = 0 := by
    ext1 n
    rw [fourierCoeff_eq_intervalIntegral _ _ 0]
    simp only [zero_add,div_one,one_smul,hw,eg,smul_eq_mul,hz,Pi.zero_apply]
  have h := has_pointwise_sum_fourier_series_of_summable
    (f := g) (by rw [ez]; exact summable_zero) (x : AddCircle (1:ℝ))
  rw [ez,eg] at h
  simp only [Pi.zero_apply,zero_smul] at h
  exact h.unique hasSum_zero

def box : Set R2 := Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1

def avg (g : R2 → ℂ) : ℂ := ∫ z in box, g z

theorem box_int {g : R2 → ℂ} (hg : Continuous g) : IntegrableOn g box := by
  apply (hg.continuousOn.integrableOn_compact
    ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod isCompact_Icc)).mono_set
  exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self

theorem avg_eq {g : R2 → ℂ} (hg : Continuous g) :
    avg g = ∫ x : ℝ in 0..1, ∫ y : ℝ in 0..1, g (x,y) := by
  simp only [intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_prod g (box_int hg)

theorem avg_swap {g : R2 → ℂ} (hg : Continuous g) :
    avg g = ∫ y : ℝ in 0..1, ∫ x : ℝ in 0..1, g (x,y) := by
  rw [avg_eq hg]
  simp only [intervalIntegral.integral_of_le zero_le_one]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact box_int hg

theorem avg_mul (u : ℂ) (g : R2 → ℂ) : avg (fun z => u * g z) = u * avg g :=
  integral_const_mul u g

theorem avg_sub {g h : R2 → ℂ} (hg : Continuous g) (hh : Continuous h) :
    avg (fun z => g z - h z) = avg g - avg h :=
  integral_sub (box_int hg) (box_int hh)

theorem avg_zero : avg (fun _ => 0) = 0 := integral_zero _ _

theorem avg_const (u : ℂ) : avg (fun _ => u) = u := by
  rw [avg_eq continuous_const]
  simp [intervalIntegral.integral_const]

theorem avg_shift {g : R2 → ℂ} (hg : Continuous g) (hp : ∀ x l, g (x+castZ l) = g x)
    (u : R2) : avg (fun z => g (z+u)) = avg g := by
  have hc : Continuous (fun z : R2 => g (z+u)) := hg.comp (by fun_prop)
  rw [avg_eq hc,avg_eq hg]
  have h (x : ℝ) : Function.Periodic (fun y : ℝ => g (u.1+x,y)) 1 :=
    fun y => by simpa [castZ] using hp (u.1+x,y) (0,1)
  have he (x : ℝ) :
      (∫ y : ℝ in 0..1, g ((x,y)+u)) = ∫ y : ℝ in 0..1, g (u.1+x,y) := by
    change (∫ y : ℝ in 0..1, g (x+u.1,y+u.2)) = _
    rw [add_comm x,intervalIntegral.integral_comp_add_right (fun y => g (u.1+x,y)) u.2,
      zero_add,add_comm 1,(h x).intervalIntegral_add_eq u.2 0,zero_add]
  simp_rw [he]
  have hp' : Function.Periodic (fun x : ℝ => ∫ y : ℝ in 0..1, g (x,y)) 1 := by
    intro x; simp only
    have ht (y : ℝ) : g (x+1,y) = g (x,y) := by simpa [castZ] using hp (x,y) (1,0)
    simp_rw [ht]
  rw [intervalIntegral.integral_comp_add_left (fun x => ∫ y : ℝ in 0..1, g (x,y)) u.1,
    add_zero,hp'.intervalIntegral_add_eq u.1 0,zero_add]

theorem two_unique (a : ℤ) {f : R2 → ℂ} (hc : Continuous f)
    (hp : ∀ x l, f (x+castZ l) = f x)
    (hz : ∀ l, avg (fun x => phase (-2*pair (a:ℝ) (castZ l) x) * f x) = 0)
    (x : R2) : f x = 0 := by
  have H (m n : ℤ) :
      (∫ s : ℝ in 0..1, wave m s * ∫ t : ℝ in 0..1, wave n t * f (s,t)) = 0 := by
    have he : (fun x => phase (-2*pair (a:ℝ) (castZ (n-a*m,m)) x) * f x) =
        fun x => wave m x.1 * (wave n x.2 * f x) := by
      funext y
      rw [← mul_assoc,wave,wave,← phase_add]
      congr 2; simp [castZ,pair]; ring
    have hg := hz (n-a*m,m)
    rw [he,avg_eq (by unfold wave phase ray; fun_prop)] at hg
    simpa only [intervalIntegral.integral_const_mul] using hg
  obtain ⟨s,t⟩ := x
  apply one_unique (f := fun u => f (s,u)) (by fun_prop)
    (fun u => by simpa [castZ] using hp (s,u) (0,1)) _ t
  intro n
  apply one_unique (f := fun r => ∫ u : ℝ in 0..1, wave n u * f (r,u)) _ _
    (fun m => H m n) s
  · apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      _ continuous_const
    unfold Function.uncurry wave phase ray; fun_prop
  · intro r; simp only
    have ht (u : ℝ) : f (r+1,u) = f (r,u) := by simpa [castZ] using hp (r,u) (1,0)
    simp_rw [ht]

#print axioms two_unique

end CDHDLog.HyperII.Series
