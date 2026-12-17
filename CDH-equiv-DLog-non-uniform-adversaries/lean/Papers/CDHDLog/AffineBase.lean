import Curves

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
pp. 5–7. Transport of reduced pairs by an invertible linear change in X
and a unit scaling of Y. No geometric Jacobian facts are assumed here.
-/
noncomputable section
namespace CDHDLog
open Polynomial
variable {p : ℕ} [Fact p.Prime] {f g : Pol p}

/-- The polynomial substitution fixes degrees. The unit c scales the
ordinate, so the transformed polynomial is the substituted f times c². -/
structure Change (f g : Pol p) where
  e : Pol p ≃+* Pol p
  c : (Pol p)ˣ
  size : ∀ a, (e a).natDegree = a.natDegree
  curve : g = (c : Pol p)^2 * e f

namespace Change
variable (T : Change f g)

def symm : Change g f where
  e := T.e.symm
  c := Units.map T.e.symm.toMonoidHom T.c⁻¹
  size a := by simpa using (T.size (T.e.symm a)).symm
  curve := by
    change f = T.e.symm (↑T.c⁻¹) ^ 2 * T.e.symm g
    apply T.e.injective
    simp only [map_mul, map_pow, RingEquiv.apply_symm_apply]
    conv_rhs => rhs; rw [T.curve]
    rw [← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]

omit [Fact p.Prime] in
include T in
theorem squarefree (h : Squarefree f) : Squarefree g := by
  rw [T.curve, (associated_unit_mul_left _ _ (T.c.isUnit.pow 2)).squarefree_iff]
  intro d hd
  have he := _root_.map_dvd T.e.symm hd
  rw [map_mul, RingEquiv.symm_apply_apply] at he
  simpa using (h _ he).map T.e

omit [Fact p.Prime] in
theorem degree_e (a : Pol p) : (T.e a).degree = a.degree := by
  by_cases ha : a = 0
  · simp [ha]
  rw [degree_eq_natDegree (show T.e a ≠ 0 by simpa), degree_eq_natDegree ha, T.size]

/-- The transformation of a v-coordinate. -/
def vert (a : Pol p) : Pol p := T.c * T.e a

theorem degree_vert (a : Pol p) : (T.vert a).degree = a.degree :=
  (degree_eq_degree_of_associated (associated_unit_mul_left _ _ T.c.isUnit)).trans (T.degree_e a)

theorem nat_assoc {a b : Pol p} (h : Associated b (T.e a)) : b.natDegree = a.natDegree := by
  rw [← T.size a]
  exact congrArg (WithBot.unbotD 0) (degree_eq_degree_of_associated h)

theorem mod_vert (v a b : Pol p) (ha : a ≠ 0) (hb : Associated b (T.e a)) :
    T.vert v % b = T.vert (v % a) := by
  have hb' : b ≠ 0 := by
    intro he
    rw [he] at hb
    have ha₀ : T.e a = 0 := by obtain ⟨u,hu⟩ := hb; simpa using hu.symm
    exact ha (by simpa using ha₀)
  have hlt : (T.vert (v % a)).degree < b.degree := by
    rw [degree_vert, degree_eq_degree_of_associated hb, T.degree_e]
    exact degree_mod_lt v ha
  apply (mod_eq_of_dvd_sub _).trans ((mod_eq_self_iff hb').mpr hlt)
  rw [hb.dvd_iff_dvd_left, vert, vert, ← mul_sub, ← map_sub]
  apply dvd_mul_of_dvd_right
  apply _root_.map_dvd
  rw [EuclideanDomain.mod_eq_sub_mul_div, sub_sub_cancel]
  exact dvd_mul_right _ _

theorem curve_sub (v : Pol p) :
    g - T.vert v ^ 2 = (T.c : Pol p)^2 * T.e (f-v^2) := by
  conv_lhs => lhs; rw [T.curve]
  rw [vert, map_sub, map_pow, mul_pow, mul_sub]

theorem divisor {u v u' : Pol p} (h : u ∣ f - v^2)
    (hu : Associated u' (T.e u)) : u' ∣ g - T.vert v ^ 2 := by
  rw [hu.dvd_iff_dvd_left, T.curve_sub]
  exact dvd_mul_of_dvd_right (_root_.map_dvd T.e h) _

def pair (a : Reduced f) : Reduced g where
  u := normalize (T.e a.u)
  v := T.vert a.v
  monic := monic_normalize (by simpa using a.monic.ne_zero)
  small := by rw [natDegree_normalize, T.size]; exact a.small
  lower := by rw [T.degree_vert, degree_normalize, T.degree_e]; exact a.lower
  divisor := T.divisor a.divisor (normalize_associated _)

theorem pair_inverse (a : Reduced f) : T.symm.pair (T.pair a) = a := by
  have hu : normalize (T.e.symm (normalize (T.e a.u))) = a.u := by
    have h := (normalize_associated (T.e a.u)).map T.e.symm
    rw [RingEquiv.symm_apply_apply] at h
    exact (normalize_eq_normalize_iff_associated.mpr h).trans a.monic.normalize_eq_self
  have hv : T.symm.vert (T.vert a.v) = a.v := by
    change T.e.symm ↑T.c⁻¹ * T.e.symm (T.c * T.e a.v) = _
    rw [← map_mul, ← mul_assoc, Units.inv_mul, one_mul, RingEquiv.symm_apply_apply]
  have ext' {x y : Reduced f} (hu : x.u = y.u) (hv : x.v = y.v) : x = y := by
    cases x; cases y; cases hu; cases hv; rfl
  exact ext' hu hv

def equiv : Reduced f ≃ Reduced g where
  toFun := T.pair
  invFun := T.symm.pair
  left_inv := T.pair_inverse
  right_inv a := by
    have hu : normalize (T.e (normalize (T.e.symm a.u))) = a.u := by
      have h := (normalize_associated (T.e.symm a.u)).map T.e
      rw [RingEquiv.apply_symm_apply] at h
      exact (normalize_eq_normalize_iff_associated.mpr h).trans a.monic.normalize_eq_self
    have hv : T.vert (T.symm.vert a.v) = a.v := by
      change T.c * T.e (T.e.symm ↑T.c⁻¹ * T.e.symm a.v) = _
      rw [map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply,
        ← mul_assoc, Units.mul_inv, one_mul]
    have ext' {x y : Reduced g} (hu : x.u = y.u) (hv : x.v = y.v) : x = y := by
      cases x; cases y; cases hu; cases hv; rfl
    exact ext' hu hv

end Change
end CDHDLog
