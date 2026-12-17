import RationalPairs

/-! The nonsplit midpoint parameter D*k² corresponds to an affine
point with x-coordinate a+k√D over the quadratic field. -/
noncomputable section
namespace CDHDLog.PointCount
open Polynomial Finset
variable {p : ℕ} [Fact p.Prime] (D : ZMod p)
abbrev Ext := QuadraticAlgebra (ZMod p) D 0
abbrev base := algebraMap (ZMod p) (Ext D)
def extend (f : Pol p) := f.map (base D)
abbrev atExt (a k : ZMod p) := (evalRingHom (⟨a,k⟩ : Ext D)).comp (mapRingHom (base D))

@[simp] theorem base_re (x : ZMod p) : (base D x).re = x := rfl
@[simp] theorem base_im (x : ZMod p) : (base D x).im = 0 := rfl

theorem atExt_lin (a k c d : ZMod p) :
    atExt D a k (lin c d) = ⟨c+d*a,d*k⟩ := by
  change (extend D (lin c d)).eval ⟨a,k⟩ = _
  ext <;> simp [extend,lin]

theorem atExt_quad (a k : ZMod p) : atExt D a k (quad a (D*k^2)) = 0 := by
  change (extend D (quad a (D*k^2))).eval ⟨a,k⟩ = _
  ext <;> simp [extend,quad,sq]; ring

theorem quad_dvd (a : ZMod p) {k : ZMod p} (hk : k ≠ 0) (g : Pol p) :
    quad a (D*k^2) ∣ g ↔ atExt D a k g = 0 := by
  constructor
  · rintro ⟨w,rfl⟩
    rw [map_mul,atExt_quad,zero_mul]
  intro hg
  let r := g % quad a (D*k^2)
  have he : atExt D a k r = 0 := by
    unfold r
    rw [EuclideanDomain.mod_eq_sub_mul_div,map_sub,map_mul,hg,atExt_quad,zero_mul,sub_zero]
  have hr : r.degree ≤ 1 := by
    by_cases hz : r = 0
    · simp [hz]
    have hl : r.degree < (quad a (D*k^2)).degree := degree_mod_lt _ (quad_monic ..).ne_zero
    rw [degree_eq_natDegree hz,degree_eq_natDegree (quad_monic ..).ne_zero,quad_degree] at hl
    have : r.natDegree < 2 := WithBot.coe_lt_coe.mp hl
    rw [degree_eq_natDegree hz]
    exact WithBot.coe_le_coe.mpr (show r.natDegree ≤ 1 by omega)
  rw [lin_form r hr,atExt_lin] at he
  have hd : r.coeff 1 * k = 0 := congrArg QuadraticAlgebra.im he
  have hc : r.coeff 0 + r.coeff 1 * a = 0 := congrArg QuadraticAlgebra.re he
  have hn := (mul_eq_zero.mp hd).resolve_right hk
  rw [hn,zero_mul,add_zero] at hc
  refine ⟨g / quad a (D*k^2),?_⟩
  apply sub_eq_zero.mp
  rw [← EuclideanDomain.mod_eq_sub_mul_div]
  change r = 0
  rw [lin_form r hr,hc,hn]
  simp [lin]

variable [Fact (¬ IsSquare D)] (f : Pol p)
def extensionSum (k : ZMod p) := ∑ a, Nat.card (Roots ((extend D f).eval ⟨a,k⟩))

theorem extension_sum : Nat.card (Points (extend D f)) = ∑ k, extensionSum D f k := by
  let e := (QuadraticAlgebra.equivProd D 0).symm
  let : Fintype (Ext D) := Fintype.ofEquiv _ e
  have he := e.sum_comp (fun z => Nat.card (Roots ((extend D f).eval z)))
  rw [Fintype.sum_prod_type,sum_comm] at he
  rw [points_sum,← he]
  rfl

omit [Fact (¬ IsSquare D)] in
theorem nonsplit_iff {k : ZMod p} (hk : k ≠ 0) (a c d : ZMod p) :
    quad a (D*k^2) ∣ f - lin c d ^ 2 ↔
      (⟨c+d*a,d*k⟩ : Ext D)^2 = (extend D f).eval ⟨a,k⟩ := by
  rw [quad_dvd D a hk,map_sub,map_pow,atExt_lin,sub_eq_zero,eq_comm]
  rfl

theorem nonsplit_count {k : ZMod p} (hk : k ≠ 0) :
    Nat.card (QuadPairs f (D*k^2)) = extensionSum D f k := by
  let : Fintype (Ext D) := Fintype.ofEquiv _ (QuadraticAlgebra.equivProd D 0).symm
  let T := fun a => Roots ((extend D f).eval ⟨a,k⟩)
  let e : QuadPairs f (D*k^2) ≃ Sigma T := {
    toFun := fun ⟨⟨a,c,d⟩,h⟩ => ⟨a,_,(nonsplit_iff D f hk a c d).mp h⟩
    invFun := fun ⟨a,⟨y,hy⟩⟩ =>
      ⟨(a,y.re-y.im/k*a,y.im/k),(nonsplit_iff D f hk _ _ _).mpr
        (by rw [sub_add_cancel,div_mul_cancel₀ _ hk,QuadraticAlgebra.mk_eta]; exact hy)⟩
    left_inv := by
      rintro ⟨⟨a,c,d⟩,h⟩
      apply Subtype.ext
      dsimp only
      rw [mul_div_cancel_right₀ _ hk,add_sub_cancel_right]
    right_inv := by
      rintro ⟨a,⟨y,hy⟩⟩
      refine Sigma.ext (by rfl) ?_
      apply heq_of_eq
      apply Subtype.ext
      dsimp only
      rw [sub_add_cancel,div_mul_cancel₀ _ hk,QuadraticAlgebra.mk_eta] }
  rw [Nat.card_congr e,Nat.card_sigma]
  rfl

#print axioms nonsplit_count
end CDHDLog.PointCount
