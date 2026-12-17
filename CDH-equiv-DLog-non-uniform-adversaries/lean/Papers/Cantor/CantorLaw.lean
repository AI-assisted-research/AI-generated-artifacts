import CantorPrep

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5.1. A single additional Cantor reduction suffices for two reduced
inputs on a quintic. Correctness is relative to the specified Jacobian law.
-/
noncomputable section
namespace CDHDLog.Machine.CantorCode
open Polynomial
variable {p : ℕ} [Fact p.Prime] {f : Pol p}

def reduceU (f u v : Pol p) :=
  if u.natDegree ≤ 2 then u else normalize ((f-v^2)/u)

def reduceV (f u v : Pol p) :=
  if u.natDegree ≤ 2 then v else (-v) % normalize ((f-v^2)/u)

theorem final_pair (hf : f.natDegree = 5) (u v : Pol p)
    (hu : u.Monic) (hmax : u.natDegree ≤ 4) (hv : v.degree < u.degree)
    (hd : u ∣ f - v^2) :
    ∃ c : Reduced f, c.u = reduceU f u v ∧ c.v = reduceV f u v ∧ Reduce f u v c := by
  by_cases h : u.natDegree ≤ 2
  · exact ⟨⟨u,v,hu,h,hv,hd⟩,by simp [reduceU,h],by simp [reduceV,h],Reduce.done (f := f) ⟨u,v,hu,h,hv,hd⟩⟩
  let w := (f-v^2)/u
  have hw : u*w = f-v^2 := EuclideanDomain.mul_div_cancel' hu.ne_zero hd
  have hn : w ≠ 0 := by
    intro he
    rw [he,mul_zero] at hw
    have hh := congrArg natDegree (sub_eq_zero.mp hw.symm)
    rw [hf,natDegree_pow] at hh
    omega
  have hm := monic_normalize hn
  have hsmall : (normalize w).natDegree ≤ 2 := by
    have hh := natDegree_sub_le f (v^2)
    rw [← hw,natDegree_mul hu.ne_zero hn,hf,natDegree_pow] at hh
    have hlt : v.natDegree < u.natDegree := by
      by_cases he : v = 0
      · simp [he]; omega
      rw [degree_eq_natDegree he,degree_eq_natDegree hu.ne_zero] at hv
      exact WithBot.coe_lt_coe.mp hv
    rw [natDegree_normalize]
    omega
  have hd' : normalize w ∣ f - (-v % normalize w)^2 := by
    apply mod_divisor
    rw [neg_sq,←hw]
    exact (normalize_associated w).dvd.trans (dvd_mul_left _ _)
  let c : Reduced f :=
    ⟨normalize w, -v % normalize w, hm,hsmall,degree_mod_lt _ hm.ne_zero,hd'⟩
  exact ⟨c,by simp [c,reduceU,h,w],by simp [c,reduceV,h,w],
    .step (lt_of_not_ge h) hd (normalize_associated w) hm (.done c)⟩

/-- Raw pair outputs. The definitions contain only bounded polynomial
arithmetic and one degree test, with no reference to the abstract law. -/
def addU (f u v w y : Pol p) :=
  let z := prepare u v w y
  reduceU f (U z u w) (V z f u v w y)

def addV (f u v w y : Pol p) :=
  let z := prepare u v w y
  reduceV f (U z u w) (V z f u v w y)

theorem addition (hf : f.natDegree = 5) (J : Jacobian f) (a b : Reduced f) :
    let := J.law
    (a+b).u = addU f a.u a.v b.u b.v ∧
    (a+b).v = addV f a.u a.v b.u b.v := by
  let := J.law
  let z := prepare a.u a.v b.u b.v
  have hz : z.valid a b := prepare_valid a b
  have hu := U_monic hz
  have hmax : (U z a.u b.u).natDegree ≤ 4 := by
    refine (natDegree_le_of_degree_le ((degree_div_le _ _).trans degree_le_natDegree)).trans ?_
    exact natDegree_mul_le.trans (Nat.add_le_add a.small b.small)
  obtain ⟨c,hc,hd,hr⟩ := final_pair hf _ _ hu hmax (degree_mod_lt _ hu.ne_zero) (V_correct hz)
  have he : a+b = c := (J.addition a b c).mpr
    ⟨z.d,z.r,z.s,z.t,hz.1,hz.2.1,hz.2.2.1,hz.2.2.2.1,hz.2.2.2.2,
      numerator_dvd hz,hr⟩
  dsimp only
  rw [he]
  exact ⟨hc,hd⟩

#print axioms addition
end CDHDLog.Machine.CantorCode
