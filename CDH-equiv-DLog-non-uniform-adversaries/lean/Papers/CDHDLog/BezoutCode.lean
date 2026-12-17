import PolynomialDivision

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5.1. Extended Euclid and its compilation for bounded polynomials.
The public recursion depth is a strict upper bound on the degree of the
second input. A zero second input finishes the computation early.
-/
noncomputable section
namespace CDHDLog.Machine
open Polynomial
variable {n p : ℕ} [Fact p.Prime]

def unitFactor (a : Pol p) := C a.leadingCoeff⁻¹

theorem normalize_formula (a : Pol p) : normalize a = unitFactor a * a := by
  by_cases ha : a = 0
  · simp [ha]
  rw [normalize_apply,Polynomial.coe_normUnit,mul_comm]
  simp [unitFactor, leadingCoeff_ne_zero.mpr ha]

structure Bez (p : ℕ) where
  d : Pol p
  r : Pol p
  s : Pol p

def euclid : ℕ → Pol p → Pol p → Bez p
  | 0,a,_ => ⟨normalize a,unitFactor a,0⟩
  | m+1,a,b =>
    if b = 0 then ⟨normalize a,unitFactor a,0⟩
    else
      let z := euclid m b (a%b)
      ⟨z.d,z.s,z.r-z.s*(a/b)⟩

def Bez.valid (z : Bez p) (a b : Pol p) : Prop :=
  z.d.Monic ∧ z.d ∣ a ∧ z.d ∣ b ∧ z.d = z.r*a + z.s*b

private theorem base_valid {a : Pol p} (ha : a ≠ 0) :
    Bez.valid ⟨normalize a,unitFactor a,0⟩ a 0 :=
  ⟨monic_normalize ha,(normalize_associated a).dvd,dvd_zero _,
    by simp [normalize_formula]⟩

theorem euclid_valid (m : ℕ) (a b : Pol p) (ha : a ≠ 0) (hb : b.degree < m) :
    (euclid m a b).valid a b := by
  induction m generalizing a b with
  | zero =>
    have h : b = 0 := by
      by_contra hn
      rw [degree_eq_natDegree hn] at hb
      simp at hb
    subst b
    exact base_valid ha
  | succ m ih =>
    rw [euclid]
    by_cases hn : b = 0
    · subst b; simp only [↓reduceIte]; exact base_valid ha
    rw [ite_eq_right hn]
    have hdeg : b.natDegree ≤ m := by
      rw [degree_eq_natDegree hn] at hb
      exact Nat.le_of_lt_succ (WithBot.coe_lt_coe.mp hb)
    have hlt : (a%b).degree < m :=
      (degree_mod_lt _ hn).trans_le ((degree_eq_natDegree hn).le.trans (WithBot.coe_le_coe.mpr hdeg))
    obtain ⟨hm,hb',hr,he⟩ := ih b (a%b) hn hlt
    refine ⟨hm,?_,hb',?_⟩
    · conv_rhs => rw [← EuclideanDomain.div_add_mod a b]
      exact dvd_add (dvd_mul_of_dvd_left hb' _) hr
    · simp only [EuclideanDomain.mod_eq_sub_mul_div] at he ⊢
      linear_combination he

namespace PolyCode
variable {A B P Q : PolyFamily n}

theorem branch {F G : Scalar n} (h : ScalarCode F) (k : ScalarCode G)
    (hp : PolyCode P) (hq : PolyCode Q) :
    PolyCode (fun s => if F s = G s then P s else Q s) := by
  obtain ⟨m,hm⟩ := hp.bound
  obtain ⟨l,hl⟩ := hq.bound
  refine ⟨⟨max m l,fun s => ?_⟩,fun i => ?_⟩
  · split
    · exact (hm s).trans (le_max_left _ _)
    · exact (hl s).trans (le_max_right _ _)
  · exact (h.branch k (hp.coeff i) (hq.coeff i)).congr (by intro s; split <;> rfl)

theorem if_zero (ha : PolyCode A) (hp : PolyCode P) (hq : PolyCode Q) :
    PolyCode (fun s => if A s = 0 then P s else Q s) :=
  (branch ha.lc ScalarCode.zero hp hq).congr (by intro s; simp)

theorem norm (ha : PolyCode A) : PolyCode (fun s => normalize (A s)) :=
  ((const ha.lc.inv).mul ha).congr (fun _ => (normalize_formula _).symm)

theorem extended (m : ℕ) (ha : PolyCode A) (hb : PolyCode B) :
    PolyCode (fun s => (euclid m (A s) (B s)).d) ∧
    PolyCode (fun s => (euclid m (A s) (B s)).r) ∧
    PolyCode (fun s => (euclid m (A s) (B s)).s) := by
  induction m generalizing A B with
  | zero => exact ⟨ha.norm,const ha.lc.inv,zero⟩
  | succ m ih =>
    obtain ⟨hd,hr,hs⟩ := ih hb (ha.mod hb)
    refine ⟨(hb.if_zero ha.norm hd).congr ?_,
      (hb.if_zero (const ha.lc.inv) hs).congr ?_,
      (hb.if_zero zero (hr.sub (hs.mul (ha.div hb)))).congr ?_⟩ <;>
      intro s <;> by_cases he : B s = 0 <;> simp only [euclid,he,↓reduceIte,unitFactor]

end PolyCode
#print axioms euclid_valid
#print axioms PolyCode.extended
end CDHDLog.Machine
