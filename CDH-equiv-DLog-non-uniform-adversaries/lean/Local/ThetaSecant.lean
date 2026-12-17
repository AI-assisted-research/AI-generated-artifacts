import ThetaTangent

/-! A nonzero hyperplane section of the conic has at most two parameters. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

variable {x y w z : Plane}

theorem linC_zero (z : Plane) : D.linC z = 0 ↔ D.Cut z := by
  simp [linC,D.E_origin (by decide : (0:Five) ≠ 1),Cut]

theorem lin_nonzero (hz : z ∉ D.null) (h : D.Cut z) : D.linA z ≠ 0 ∨ D.linB z ≠ 0 := by
  by_contra! hn
  obtain ⟨t,ht,ht'⟩ := D.non_null hz
  have he := D.k_expand ht z
  rw [hn.1,hn.2,(D.linC_zero _).mpr h,mul_zero,mul_zero,mul_zero,add_zero,add_zero] at he
  rw [D.k_swap,he,neg_zero] at ht'
  exact ht' rfl

theorem linear_unique (hz : z ∉ D.null) (h : D.Cut z) {u v : Res v}
    (hu : D.conic u z = 0) (hv : D.conic v z = 0) : u = v := by
  by_contra hne
  have hc := (D.linC_zero z).mpr h
  simp only [conic,hc,mul_zero,add_zero] at hu hv
  have hb : D.linB z = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (D.slope_ne 1) D.root_one_ne)
      (sub_ne_zero.mpr hne))
    rw [mul_zero]
    linear_combination v*hu-u*hv
  rw [hb,mul_zero,add_zero] at hu hv
  exact hne ((mul_right_cancel₀ ((D.lin_nonzero hz h).resolve_right (not_not.mpr hb)))
    (hu.trans hv.symm))

theorem quadratic_unique (h : ¬ D.Cut z) {u t r : Res v}
    (hu : D.conic u z = 0) (ht : D.conic t z = 0) (hr : D.conic r z = 0)
    (hut : u ≠ t) (hur : u ≠ r) (htr : t ≠ r) : False := by
  have hc := mt (D.linC_zero z).mp h
  apply mul_ne_zero (mul_ne_zero (D.slope_ne 1) hc) (mul_ne_zero (sub_ne_zero.mpr hut)
    (mul_ne_zero (sub_ne_zero.mpr hur) (sub_ne_zero.mpr htr)))
  unfold conic at hu ht hr
  linear_combination (u-t)*hr + (t-r)*hu + (r-u)*ht

theorem conic_zero (hx : D.Affine x) (h : D.K x z = 0) : D.conic (D.param x) z = 0 := by
  obtain ⟨r,hr,he⟩ := D.k_conic hx
  rw [he] at h
  exact (mul_eq_zero.mp h).resolve_left hr

theorem two_hit (hz : z ∉ D.null) (hx : D.Affine x) (hy : D.Affine y)
    (hu : D.K x z = 0) (hv : D.K y z = 0) (hne : ¬ D.Same x y) : ¬ D.Cut z :=
  fun h => hne (D.same_of_param hx hy (D.linear_unique hz h (D.conic_zero hx hu) (D.conic_zero hy hv)))

#print axioms quadratic_unique

theorem hit_origin (hu : D.K x z = 0) (h : x ∈ D.null) : D.Cut z := by
  rw [← D.linC_zero,linC,((D.mem_null.mp h).zero _).mp hu,zero_div]

theorem secant (hz : z ∉ D.null) (hx : D.Cut x) (hy : D.Cut y) (hw : D.Cut w)
    (hu : D.K x z = 0) (hv : D.K y z = 0) (hr : D.K w z = 0)
    (hxy : ¬ D.Same x y) : D.Same x w ∨ D.Same y w := by
  by_contra! h
  have hn {a b : Plane} (he : ¬ D.Same a b) (ha : a ∈ D.null) : b ∉ D.null :=
    fun hb => he ((D.mem_null.mp ha).trans (D.mem_null.mp hb).symm)
  by_cases hx' : x ∈ D.null
  · exact D.two_hit hz ⟨hy,hn hxy hx'⟩ ⟨hw,hn h.1 hx'⟩ hv hr h.2 (D.hit_origin hu hx')
  have ax : D.Affine x := ⟨hx,hx'⟩
  by_cases hy' : y ∈ D.null
  · exact D.two_hit hz ax ⟨hw,hn h.2 hy'⟩ hu hr h.1 (D.hit_origin hv hy')
  have ay : D.Affine y := ⟨hy,hy'⟩
  have he := D.two_hit hz ax ay hu hv hxy
  have aw : D.Affine w := ⟨hw,mt (D.hit_origin hr) he⟩
  exact D.quadratic_unique he (D.conic_zero ax hu) (D.conic_zero ay hv) (D.conic_zero aw hr)
    (mt (D.same_of_param ax ay) hxy) (mt (D.same_of_param ax aw) h.1)
    (mt (D.same_of_param ay aw) h.2)

#print axioms secant

end Normalized
end CDHDLog.HyperII.Series
