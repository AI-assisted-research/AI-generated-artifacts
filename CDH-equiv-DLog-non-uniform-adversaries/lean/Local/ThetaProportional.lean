import ThetaQuadrics

/-! Proportional Kummer rows and simultaneous nonvanishing. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

def Same (x y : Plane) := ∃ k : Res v, k ≠ 0 ∧ ∀ t, D.K x t = k * D.K y t

@[refl] theorem same_refl (x : Plane) : D.Same x x := ⟨1,one_ne_zero,by simp⟩
theorem same_neg (x : Plane) : D.Same (-x) x := ⟨1,one_ne_zero,by simp⟩
theorem same_lat {x y : Plane} (h : Rel c x y) : D.Same x y := by
  obtain ⟨l,rfl⟩ := h
  exact ⟨_,pow_ne_zero _ (chi_ne v c y _),fun t => D.k_period y t l⟩

variable {D} {x y z : Plane}
@[symm] theorem Same.symm (h : D.Same x y) : D.Same y x := by
  obtain ⟨k,hk,h⟩ := h
  exact ⟨_,inv_ne_zero hk,fun t => by rw [h,inv_mul_cancel_left₀ hk]⟩

theorem Same.trans (h : D.Same x y) (h' : D.Same y z) : D.Same x z := by
  obtain ⟨k,hk,h⟩ := h
  obtain ⟨u,hu,h'⟩ := h'
  exact ⟨_,mul_ne_zero hk hu,fun t => by rw [h,h',mul_assoc]⟩

theorem Same.ne (h : D.Same x y) (t : Plane) : D.K x t ≠ 0 ↔ D.K y t ≠ 0 := by
  obtain ⟨k,hk,h⟩ := h
  rw [h,mul_ne_zero_iff]; simp [hk]
theorem Same.zero (h : D.Same x y) (t : Plane) : D.K x t = 0 ↔ D.K y t = 0 :=
  not_iff_not.mp (h.ne t)
theorem Same.cut (h : D.Same x y) : D.Cut x ↔ D.Cut y := by rw [D.cut_iff,D.cut_iff,h.zero]
theorem Same.swap (h : D.Same x y) : D.K x y = 0 := (h.zero _).mpr (D.k_self y)

theorem Same.shift (h : D.Same x y) (u : T2) : D.Same (x+node c u) (y+node c u) := by
  obtain ⟨k,hk,h⟩ := h
  let l := lift2 u
  refine ⟨k * chi v c (x-y) (lat c l),mul_ne_zero hk (chi_ne _ _ _ _),fun t => ?_⟩
  obtain ⟨w,rfl⟩ : ∃ w, t = w+node c u := ⟨_,(sub_add_cancel t (node c u)).symm⟩
  rw [node,D.k_half,D.k_half,h,chi_add,chi_add,chi_sub]
  dsimp only [l]; field_simp

variable (D)
theorem common_node (x y : Plane) : ∃ t, D.K x (node c t) ≠ 0 ∧ D.K y (node c t) ≠ 0 := by
  by_contra! h
  have he := D.quad_eq (D.mono_mem x y) D.quadrics.zero_mem fun t => by
    change D.K x (node c t) * D.K y (node c t) = 0
    by_cases hn : D.K x (node c t) = 0
    · rw [hn,zero_mul]
    · rw [h t hn,mul_zero]
  obtain ⟨u,hu⟩ := D.k_some x
  obtain ⟨w,hw⟩ := D.k_some y
  have hx : D.K x (node c w) = 0 := by by_contra hy; exact hw (h w hy)
  have hh := congrFun he (ev v (node c u)+ev v (node c w))
  change (D.K x _ + D.K x _) * (D.K y _ + D.K y _) = 0 at hh
  rw [hx,h u hu,zero_add,add_zero] at hh
  exact mul_ne_zero hu hw hh

#print axioms common_node

end Normalized
end CDHDLog.HyperII.Series
