import Projection
import Generators

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
p. 5. Derive uniqueness of nonzero affine sums from the reduced Cantor law.
This uses the law in the definition of Jacobian and does not construct it.
-/
noncomputable section
namespace CDHDLog
open Polynomial
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {f : Pol p}

private theorem short_reduce {u v : Pol p} {a : Reduced f}
    (h : Reduce f u v a) (hu : u.natDegree ≤ 2) : a.u = u ∧ a.v = v := by
  cases h with
  | done => exact ⟨rfl,rfl⟩
  | step hlt => exact False.elim ((not_lt.mpr hu) hlt)

private theorem reduced_eq {a b : Reduced f} (hu : a.u = b.u) (hv : a.v = b.v) :
    a = b := by
  cases a; cases b; cases hu; cases hv; rfl

/-- The nonzero sum of two point classes stores their abscissae in u and
interpolates both ordinates in v, also when the points coincide. -/
theorem affine_sum (J : Jacobian f) {x y z w : ZMod p}
    (h : y^2 = f.eval x) (k : w^2 = f.eval z) (D : Reduced f)
    (he : let := J.law; affine f x y h + affine f z w k = D)
    (hn : let := J.law; D ≠ 0) :
    D.u = (X-C x)*(X-C z) ∧ D.v.eval x = y ∧ D.v.eval z = w := by
  let := J.law
  obtain ⟨d,a,b,c,hm,hx,hz,_,hd,_,hr⟩ := (J.addition _ _ D).mp he
  simp only [affine] at hx hz hd hr
  have h1 : d = 1 := by
    by_contra hne
    have hl : 1 ≤ d.natDegree := Nat.pos_of_ne_zero
      (fun he => hne (eq_one_of_monic_natDegree_zero hm he))
    have hx' := eq_of_monic_of_dvd_of_natDegree_le hm (monic_X_sub_C x) hx (by simpa)
    have hz' := eq_of_monic_of_dvd_of_natDegree_le hm (monic_X_sub_C z) hz (by simpa)
    rw [hx', hz', ← sq, EuclideanDomain.div_self (pow_ne_zero 2 hm.ne_zero),
      EuclideanDomain.mod_one] at hr
    obtain ⟨hu,hv⟩ := short_reduce hr (by simp)
    exact hn (reduced_eq (hu.trans J.zeroU.symm) (hv.trans J.zeroV.symm))
  rw [h1] at hr hd
  rw [one_pow, EuclideanDomain.div_one, EuclideanDomain.div_one,
      EuclideanDomain.mod_eq_sub_mul_div] at hr
  obtain ⟨hu,hv⟩ := short_reduce hr (by
    rw [natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)]
    simp)
  refine ⟨hu, ?_, ?_⟩
  · have hb := congrArg (eval x) hd
    rw [hv]
    simp [← h] at hb ⊢
    linear_combination -y * hb
  · have hb := congrArg (eval z) hd
    rw [hv]
    simp [← k] at hb ⊢
    linear_combination -w * hb

def pointClass (J : Jacobian f) (t : ZMod p × ZMod p) : Reduced f :=
  let := J.law
  if h : t.2^2 = f.eval t.1 then affine f t.1 t.2 h else 0

/-- An unordered pair is recovered by picking a root of u, cancelling the
corresponding linear factor, and evaluating the common v at each root. -/
theorem class_unique (J : Jacobian f) (S : Finset (ZMod p × ZMod p))
    (hs : ∀ t ∈ S, t.2^2 = f.eval t.1) :
    let := J.law; pairUnique S (pointClass J) := by
  let := J.law
  have hu (t) (ht : t ∈ S) : (pointClass J t).u = X - C t.1 := by
    simp [pointClass, hs t ht, affine]
  have hv (t) (ht : t ∈ S) : (pointClass J t).v = C t.2 := by
    simp [pointClass, hs t ht, affine]
  constructor
  · intro s hs' t ht e
    exact Prod.ext (C_injective (sub_right_inj.mp ((hu s hs').symm.trans
      ((congrArg Reduced.u e).trans (hu t ht)))))
      (C_injective ((hv s hs').symm.trans ((congrArg Reduced.v e).trans (hv t ht))))
  intro a ha b hb c hc d hd hn he
  let D := pointClass J a + pointClass J b
  have h₁ : affine f a.1 a.2 (hs a ha) + affine f b.1 b.2 (hs b hb) = D := by
    simp [D, pointClass, hs a ha, hs b hb]
  have h₂ : affine f c.1 c.2 (hs c hc) + affine f d.1 d.2 (hs d hd) = D := by
    change _ = pointClass J a + pointClass J b
    rw [he]
    simp [pointClass, hs c hc, hs d hd]
  obtain ⟨hab,ea,eb⟩ := affine_sum J _ _ D h₁ hn
  obtain ⟨hcd,ec,ed⟩ := affine_sum J _ _ D h₂ hn
  have hu' := hab.symm.trans hcd
  have e := congrArg (eval a.1) hu'
  simp [eq_comm (a := (0 : ZMod p)), sub_eq_zero] at e
  rcases e with e|e
  · rw [e] at hu'
    have hbd := C_injective (sub_right_inj.mp (mul_left_cancel₀ (X_sub_C_ne_zero _) hu'))
    exact Or.inl ⟨Prod.ext e (by rw [← ea, e, ec]),Prod.ext hbd (by rw [← eb, hbd, ed])⟩
  · rw [e, mul_comm (X - C c.1)] at hu'
    have hbc := C_injective (sub_right_inj.mp (mul_left_cancel₀ (X_sub_C_ne_zero _) hu'))
    exact Or.inr ⟨Prod.ext e (by rw [← ea, e, ed]),Prod.ext hbc (by rw [← eb, hbc, ec])⟩

#print axioms class_unique
end CDHDLog
