import AffineLaw

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
pp. 5–7. Linear substitutions for the abscissa and ordinate, including
the compatibility of polynomial gcd tests with nonzero scaling.
-/
noncomputable section
namespace CDHDLog.Change
open Polynomial
variable {p : ℕ} [Fact p.Prime] {f g : Pol p}

/-- X ↦ m X. -/
def stretch (m : ZMod p) (hm : m ≠ 0) : Pol p ≃+* Pol p where
  toFun a := a.comp (C m * X)
  invFun a := a.comp (C m⁻¹ * X)
  map_mul' _ _ := mul_comp _ _ _
  map_add' _ _ := add_comp
  left_inv a := by
    simp only [comp_assoc,mul_comp,C_comp,X_comp,← mul_assoc,← map_mul,mul_inv_cancel₀ hm,map_one,
      one_mul,comp_X]
  right_inv a := by
    simp only [comp_assoc,mul_comp,C_comp,X_comp,← mul_assoc,← map_mul,inv_mul_cancel₀ hm,map_one,
      one_mul,comp_X]

/-- X ↦ X + r. -/
def shift (r : ZMod p) : Pol p ≃+* Pol p where
  toFun a := a.comp (X + C r)
  invFun a := a.comp (X - C r)
  map_mul' _ _ := mul_comp _ _ _
  map_add' _ _ := add_comp
  left_inv a := by simp [comp_assoc,add_comp]
  right_inv a := by simp [comp_assoc,sub_comp]

def scale (m k : ZMod p) (hm : m ≠ 0) (hk : k ≠ 0)
    (he : g = C k ^ 2 * f.comp (C m * X)) : Change f g where
  e := stretch m hm
  c := Units.map C.toMonoidHom (Units.mk0 k hk)
  size a := by
    change (a.comp _).natDegree = _
    rw [natDegree_comp,natDegree_C_mul_X m hm,mul_one]
  curve := he

def translate (r : ZMod p) (he : g = f.comp (X + C r)) : Change f g where
  e := shift r
  c := 1
  size a := by
    change (a.comp _).natDegree = _
    rw [natDegree_comp,natDegree_X_add_C,mul_one]
  curve := by rw [Units.val_one, one_pow, one_mul]; exact he

theorem eval_scale {m k : ZMod p} (he : g = C k ^ 2 * f.comp (C m * X)) (x : ZMod p) :
    g.eval x = k^2 * f.eval (m*x) := by rw [he]; simp [eval_comp]

theorem greedy_scale {m k : ZMod p} (hm : m ≠ 0) (hk : k ≠ 0)
    (he : g = C k ^ 2 * f.comp (C m * X)) {c : Fin (ell p) → ZMod p}
    (hc : greedy f c) : greedy g c := by
  let e := stretch m hm
  have eq (r : ZMod p) : g.comp (C r * X) = C k ^ 2 * e (f.comp (C r * X)) := by
    change _ = _ * (f.comp _).comp (C m * X)
    rw [he,mul_comp,pow_comp,C_comp,comp_assoc,comp_assoc,mul_comp,C_comp,X_comp,
      mul_comp,C_comp,X_comp,mul_left_comm (C m)]
  have hu : IsUnit (C k ^ 2) := (IsUnit.mk0 k hk |>.map C).pow 2
  have cp (x y : Pol p) : IsCoprime (C k ^ 2 * e x) (C k ^ 2 * e y) ↔ IsCoprime x y := by
    constructor
    · intro h
      have hh := IsCoprime.mono (dvd_mul_left _ _) (dvd_mul_left _ _) h
      simpa using hh.map e.symm.toRingHom
    · intro h
      exact IsCoprime.mono (associated_unit_mul_left _ _ hu).dvd
        (associated_unit_mul_left _ _ hu).dvd (h.map e.toRingHom)
  have av (i r) : available g c i r ↔ available f c i r := by
    simp only [available,eq,cp]
  intro j
  exact ⟨(av j _).mpr (hc j).1,fun r h => (hc j).2 _ ((av j r).mp h)⟩

/-- A point with old coordinates (m x, y/k) has new coordinates (x,y). -/
theorem point_scale (J : Jacobian f) {m k : ZMod p} (hm : m ≠ 0) (hk : k ≠ 0)
    (he : g = C k ^ 2 * f.comp (C m * X)) {x y : ZMod p}
    (h : pointGenerates J (m*x) (y/k)) :
    pointGenerates ((scale m k hm hk he).jacobian J) x y := by
  let T := scale m k hm hk he
  obtain ⟨a,hu,hv,hg⟩ := h
  refine ⟨T.pair a,?_,?_,T.generator J a hg⟩
  · have ea : T.e a.u = C m * (X-C x) := by
      change a.u.comp _ = _
      rw [hu,sub_comp,X_comp,C_comp,map_mul,mul_sub]
    apply eq_of_monic_of_associated (T.pair a).monic (monic_X_sub_C x)
    refine (normalize_associated (T.e a.u)).trans ?_
    rw [ea]
    exact associated_unit_mul_left _ _ ((IsUnit.mk0 m hm).map C)
  · change C k * a.v.comp _ = _
    rw [hv,C_comp,← map_mul,mul_div_cancel₀ _ hk]
end CDHDLog.Change
