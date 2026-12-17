import AffineBase

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
pp. 5–7. Transport of Cantor reduction, addition and the group law.
-/
noncomputable section
namespace CDHDLog.Change
open Polynomial
variable {p : ℕ} [Fact p.Prime] {f g : Pol p} (T : Change f g)

private theorem div_assoc {a b a' b' : Pol p}
    (ha : Associated a' (T.e a)) (hb : Associated b' (T.e b))
    (h : b ∣ a) (hn : b ≠ 0) : Associated (a'/b') (T.e (a/b)) := by
  have hn' : b' ≠ 0 := by
    intro he
    obtain ⟨u,hu⟩ := hb
    rw [he, zero_mul] at hu
    exact hn (by simpa using hu.symm)
  have h' : b' ∣ a' := hb.dvd_iff_dvd_left.mpr
    (ha.dvd_iff_dvd_right.mpr (_root_.map_dvd T.e h))
  refine Associated.of_mul_left ?_ hb hn'
  rw [EuclideanDomain.mul_div_cancel' hn' h', ← map_mul, EuclideanDomain.mul_div_cancel' hn h]
  exact ha

theorem reduction {u v : Pol p} {a : Reduced f} (h : Reduce f u v a)
    {w : Pol p} (hm : w.Monic) (hw : Associated w (T.e u)) :
    Reduce g w (T.vert v) (T.pair a) := by
  induction h generalizing w with
  | done a =>
    have he := eq_of_monic_of_associated hm (T.pair a).monic
      (hw.trans (associated_normalize _))
    rw [he]
    exact .done (T.pair a)
  | @step u v u' a hdeg hdiv hass hmon hr ih =>
    have hn : u ≠ 0 := by intro h; simp [h] at hdeg
    have hu : Associated (g - T.vert v ^ 2) (T.e (f-v^2)) := by
      rw [T.curve_sub]
      exact associated_unit_mul_left _ _ (T.c.isUnit.pow 2)
    have hq := T.div_assoc hu hw hdiv hn
    have hw' := normalize_associated (T.e u')
    have hm' := monic_normalize (show T.e u' ≠ 0 by simpa using hmon.ne_zero)
    refine .step (by rw [T.nat_assoc hw]; exact hdeg) (T.divisor hdiv hw)
      (hw'.trans ((hass.map T.e).trans hq.symm)) hm' ?_
    have hneg : -T.vert v = T.vert (-v) := by simp [vert]
    rw [hneg, T.mod_vert _ _ _ hmon.ne_zero hw']
    exact ih hm' hw'

theorem cantor {a b z : Reduced f} (h : Cantor a b z) :
    Cantor (T.pair a) (T.pair b) (T.pair z) := by
  obtain ⟨d,r,s,t,hd,ha,hb,hv,he,hdiv,hr⟩ := h
  let d' := normalize (T.e d)
  let a' := T.pair a
  let b' := T.pair b
  have hd' : d'.Monic := monic_normalize (by simpa using hd.ne_zero)
  have ad : Associated d' (T.e d) := normalize_associated _
  have aa : Associated a'.u (T.e a.u) := normalize_associated _
  have ab : Associated b'.u (T.e b.u) := normalize_associated _
  have ha' := ad.dvd_iff_dvd_left.mpr (aa.dvd_iff_dvd_right.mpr (_root_.map_dvd T.e ha))
  have hb' := ad.dvd_iff_dvd_left.mpr (ab.dvd_iff_dvd_right.mpr (_root_.map_dvd T.e hb))
  have hv' : d' ∣ a'.v + b'.v := by
    change d' ∣ T.vert a.v + T.vert b.v
    rw [ad.dvd_iff_dvd_left, vert, vert, ← mul_add, ← map_add]
    exact dvd_mul_of_dvd_right (_root_.map_dvd T.e hv) _
  obtain ⟨α,hα⟩ := aa
  obtain ⟨β,hβ⟩ := ab
  obtain ⟨δ,hδ⟩ := ad.symm
  let r' := T.e r * α * δ
  let s' := T.e s * β * δ
  let t' := T.e t * ↑T.c⁻¹ * δ
  have er : r' * a'.u = T.e (r * a.u) * δ := by
    rw [map_mul, ← hα]; unfold r'; ring
  have es : s' * b'.u = T.e (s * b.u) * δ := by
    rw [map_mul, ← hβ]; unfold s'; ring
  have et : t' * T.c = T.e t * δ := by
    unfold t'
    rw [mul_right_comm, mul_assoc (T.e t), Units.inv_mul, mul_one]
  refine ⟨d',r',s',t',hd',ha',hb',hv',?_,?_⟩
  · change d' = r'*a'.u + s'*b'.u + t'*(T.vert a.v + T.vert b.v)
    rw [er, es, vert, vert, ← mul_add, ← mul_assoc t', et, ← hδ, he,
      map_add, map_add]
    simp only [map_mul,map_add]
    ring
  let u := (a.u * b.u) / d^2
  let u' := (a'.u * b'.u) / d'^2
  let v := r * a.u * b.v + s * b.u * a.v + t * (a.v * b.v + f)
  let v' := r' * a'.u * b'.v + s' * b'.u * a'.v + t' * (a'.v * b'.v + g)
  change d' ∣ v' ∧ Reduce g u' (v' / d' % u') (T.pair z)
  have ev : v' = (T.e v * T.c) * δ := by
    unfold v'
    rw [er,es]
    have hmul : a'.v*b'.v + g = T.c * (T.c * T.e (a.v*b.v + f)) := by
      change T.vert a.v * T.vert b.v + g = _
      conv_lhs => rhs; rw [T.curve]
      rw [vert,vert,map_add,map_mul]
      ring
    rw [hmul, ← mul_assoc t', et]
    change _ * T.vert b.v + _ * T.vert a.v + _ = _
    simp only [v, vert, map_add, map_mul]
    ring
  have hdv : d' * T.vert (v / d) = v' := by
    rw [ev, ← hδ, vert]
    have he' : T.e d * T.e (v/d) = T.e v :=
      by rw [← map_mul, EuclideanDomain.mul_div_cancel' hd.ne_zero hdiv]
    calc
      _ = T.e d * T.e (v/d) * T.c * δ := by ring
      _ = _ := by rw [he']
  have hvd : d' ∣ v' := ⟨_,hdv.symm⟩
  refine ⟨hvd,?_⟩
  have heq : v'/d' = T.vert (v/d) := mul_left_cancel₀ hd'.ne_zero
    ((EuclideanDomain.mul_div_cancel' hd'.ne_zero hvd).trans hdv.symm)
  have hdd : d^2 ∣ a.u * b.u := by rw [sq]; exact mul_dvd_mul ha hb
  have hdd' : d'^2 ∣ a'.u * b'.u := by rw [sq]; exact mul_dvd_mul ha' hb'
  have hu : u ≠ 0 := by
    intro he'
    have h := EuclideanDomain.mul_div_cancel' (pow_ne_zero 2 hd.ne_zero) hdd
    change d^2 * u = _ at h
    rw [he',mul_zero] at h
    exact mul_ne_zero a.monic.ne_zero b.monic.ne_zero h.symm
  have hm : u'.Monic := by
    have h := EuclideanDomain.mul_div_cancel' (pow_ne_zero 2 hd'.ne_zero) hdd'
    have hmon : (d'^2 * u').Monic := h.symm ▸ (a'.monic.mul b'.monic)
    exact (hd'.pow 2).of_mul_monic_left hmon
  have hu' : Associated u' (T.e u) := by
    apply T.div_assoc _ _ hdd (pow_ne_zero 2 hd.ne_zero)
    · rw [map_mul]
      exact (normalize_associated _).mul_mul (normalize_associated _)
    · rw [map_pow,sq,sq]; exact ad.mul_mul ad
  rw [heq, T.mod_vert _ _ _ hu hu']
  exact T.reduction hr hm hu'

/-- Transporting the law gives the *same* Cantor specification in the
new coordinates. The reverse implication uses the inverse substitution. -/
def jacobian (J : Jacobian f) : Jacobian g :=
  let := J.law
  let := J.finite
  let := T.equiv.symm.addCommGroup
  { law := inferInstance
    finite := Fintype.ofEquiv _ T.equiv
    zeroU := by
      change normalize (T.e (0 : Reduced f).u) = 1
      rw [J.zeroU, map_one, normalize_one]
    zeroV := by
      change T.vert (0 : Reduced f).v = 0
      simp [vert,J.zeroV]
    addition := by
      intro a b c
      change T.equiv (T.equiv.symm a + T.equiv.symm b) = c ↔ _
      rw [← Equiv.eq_symm_apply, J.addition]
      constructor
      · intro h
        have h' := T.cantor h
        change Cantor (T.equiv (T.equiv.symm a)) (T.equiv (T.equiv.symm b))
          (T.equiv (T.equiv.symm c)) at h'
        simpa using h'
      · exact fun h => T.symm.cantor h }

theorem card (J : Jacobian f) : cardJ (T.jacobian J) = cardJ J := by
  let := J.finite
  let := (T.jacobian J).finite
  exact Fintype.card_congr T.equiv.symm

theorem generator (J : Jacobian f) (a : Reduced f) (h : generates J a) :
    generates (T.jacobian J) (T.pair a) := by
  let := J.law
  let := (T.jacobian J).law
  intro b
  obtain ⟨n,hn⟩ := h (T.equiv.symm b)
  refine ⟨n,?_⟩
  let E : Reduced g ≃+ Reduced f := T.equiv.symm.addEquiv
  apply E.injective
  rw [map_nsmul]
  change n • T.equiv.symm (T.equiv a) = T.equiv.symm b
  rw [Equiv.symm_apply_apply,hn]

#print axioms cantor
#print axioms jacobian
#print axioms generator
end CDHDLog.Change
