import CantorLaw

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5.1. Compilation of Cantor's bounded-degree algorithms to the finite
field language. No group-law oracle or hidden coefficient reading occurs.
-/
noncomputable section
namespace CDHDLog.Machine
open Polynomial
variable {n : ℕ} {F A B U₁ V₁ U₂ V₂ : PolyFamily n}

theorem PolyCode.degree_test (hf : PolyCode F) (ha : PolyCode A) (hb : PolyCode B) :
    PolyCode (fun s => if (F s).natDegree ≤ 2 then A s else B s) := by
  obtain ⟨m,hm⟩ := ha.bound
  obtain ⟨l,hl⟩ := hb.bound
  refine ⟨⟨max m l,fun s => ?_⟩,fun i => ?_⟩
  · split
    · exact (hm s).trans (le_max_left _ _)
    · exact (hl s).trans (le_max_right _ _)
  · apply hf.by_degree
    intro d
    by_cases h : d ≤ 2
    · exact ⟨_,ha.coeff i,fun s hs => by simp [hs,h]⟩
    · exact ⟨_,hb.coeff i,fun s hs => by simp [hs,h]⟩

namespace CantorCode

theorem prepared (u : PolyCode U₁) (v : PolyCode V₁) (w : PolyCode U₂) (y : PolyCode V₂) :
    let z := fun s => prepare (U₁ s) (V₁ s) (U₂ s) (V₂ s)
    PolyCode (fun s => (z s).d) ∧ PolyCode (fun s => (z s).r) ∧
    PolyCode (fun s => (z s).s) ∧ PolyCode (fun s => (z s).t) := by
  obtain ⟨hd,ha,hb⟩ := PolyCode.extended 3 u w
  obtain ⟨hd',hr,hs⟩ := PolyCode.extended 3 hd (v.add y)
  exact ⟨hd',hr.mul ha,hr.mul hb,hs⟩

theorem composed (f : PolyCode F)
    (u : PolyCode U₁) (v : PolyCode V₁) (w : PolyCode U₂) (y : PolyCode V₂) :
    let z := fun s => prepare (U₁ s) (V₁ s) (U₂ s) (V₂ s)
    PolyCode (fun s => U (z s) (U₁ s) (U₂ s)) ∧
    PolyCode (fun s => V (z s) (F s) (U₁ s) (V₁ s) (U₂ s) (V₂ s)) := by
  obtain ⟨hd,hr,hs,ht⟩ := prepared u v w y
  have hu := (u.mul w).div (hd.pow 2)
  have hn := (((hr.mul u).mul y).add ((hs.mul w).mul v)).add (ht.mul ((v.mul y).add f))
  exact ⟨hu,(hn.div hd).mod hu⟩

/-- The implementation is total on all coefficient slots. It computes
the Jacobian sum when the two input pairs are reduced. -/
theorem compiled (f : PolyCode F)
    (u : PolyCode U₁) (v : PolyCode V₁) (w : PolyCode U₂) (y : PolyCode V₂) :
    PolyCode (fun s => addU (F s) (U₁ s) (V₁ s) (U₂ s) (V₂ s)) ∧
    PolyCode (fun s => addV (F s) (U₁ s) (V₁ s) (U₂ s) (V₂ s)) := by
  obtain ⟨hu,hv⟩ := composed f u v w y
  have ht := ((f.sub (hv.pow 2)).div hu).norm
  exact ⟨hu.degree_test hu ht,hu.degree_test hv (hv.neg.mod ht)⟩

end CantorCode

namespace FieldExpr

theorem affine_time (x : FieldExpr n) (k l : ℕ) (hl : 1 ≤ l) :
    x.time k l ≤ x.time k 1 * l ∧ x.calls l ≤ x.calls 1 * l := by
  induction x generalizing k with
  | one => exact ⟨Nat.le_mul_of_pos_right _ hl,Nat.zero_le _⟩
  | var i => exact ⟨Nat.le_mul_of_pos_right _ hl,Nat.zero_le _⟩
  | neg x ih =>
    obtain ⟨hx,hc⟩ := ih k
    simp only [time,calls,Nat.add_mul,one_mul]
    omega
  | add x y ih jh | mul x y ih jh =>
    obtain ⟨hx,hc⟩ := ih k
    obtain ⟨hy,hd⟩ := jh (k+1)
    simp only [time,calls,Nat.add_mul,one_mul]
    omega
  | inv x ih =>
    obtain ⟨hx,hc⟩ := ih k
    simp only [time,calls,Nat.add_mul,one_mul,mul_one]
    have := Nat.le_mul_of_pos_right (1+19*k) hl
    have := Nat.le_mul_of_pos_right (19*k) hl
    omega
end FieldExpr

theorem Decision.linear (d : Decision n) (l : ℕ) (hl : 1 ≤ l) :
    d.time l ≤ d.time 1 * l ∧ d.calls l ≤ d.calls 1 * l := by
  induction d with
  | leaf x =>
    obtain ⟨ht,hc⟩ := FieldExpr.affine_time x 0 l hl
    simp only [time,calls,Nat.add_mul]
    omega
  | test x y a b ih jh =>
    obtain ⟨hx,hc⟩ := FieldExpr.affine_time x 0 l hl
    obtain ⟨hy,hd⟩ := FieldExpr.affine_time y 1 l hl
    simp only [time,calls,Nat.add_mul,max_mul_of_nonneg _ _ (Nat.zero_le l),one_mul]
    omega

#print axioms CantorCode.compiled
#print axioms Decision.linear
end CDHDLog.Machine
