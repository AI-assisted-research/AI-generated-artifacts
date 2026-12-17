import Greedy
import CurveCode

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5.2. A variant of the public trial sequence suggested by the coordinating
Codex agent. Greedy choices witness coverage, but need never be computed.
-/
noncomputable section
namespace CDHDLog
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {f : Pol p} {b : ℝ}

/-- The public outer multiplier visits 1,...,25ℓ. Zero multipliers can
be skipped before testing for a square. -/
def candidates (f : Pol p) :=
  (List.range (25 * ell p)).flatMap fun j =>
    (List.range (1000 * ell p^2)).map fun i => ((j+1 : ℕ) : ZMod p) * f.eval 0 ^ i

theorem candidate_count (f : Pol p) : (candidates f).length = 25000 * ell p^3 := by
  simp [candidates,List.length_flatMap]
  ring

theorem candidate_budget (f : Pol p) :
    (candidates f).length * (2*ell p+5) ≤ 175000 * ell p^4 := by
  have hl := Nat.clog_pos (by decide : 1 < 2) (Fact.out : p.Prime).one_lt
  rw [candidate_count]
  calc
    _ ≤ 25000*ell p^3 * (7*ell p) :=
      Nat.mul_le_mul_left _ (by unfold ell; omega)
    _ = _ := by ring

theorem candidate_coverage (hf : f.natDegree = 5) (hz : f.eval 0 ≠ 0)
    (c : Fin (ell p) → ZMod p) (hc : greedy f c) :
    ∀ r ∈ multipliers f c, r ∈ candidates f := by
  intro r hr
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
  have hlo : (c j).val ≠ 0 := by
    intro he
    exact (hc j).1.1 (by simpa using congrArg (Nat.cast : ℕ → ZMod p) he)
  have hhi : (c j).val ≤ 25*ell p := by
    by_cases h : 25*ell p < p
    · obtain ⟨y,hy,hy'⟩ := Character.next_exists hf hz c j (by omega)
      exact ((hc j).2 y hy).trans (by omega)
    · have := (c j).val_lt
      omega
  refine List.mem_flatMap.mpr ⟨(c j).val-1,List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,?_⟩⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ (c j).val),ZMod.natCast_zmod_val]

def selectCandidate (f : Pol p) (x : ZMod p) :=
  (candidates f).find? fun r => decide (r ≠ 0 ∧ IsSquare (f.eval (r*x)))

theorem select_success (hf : f.natDegree = 5) (J : Jacobian f) (hg : goodCurve b f J)
    (c : Fin (ell p) → ZMod p) (hc : coordinates J c) (x : ZMod p) (hx : x ≠ 0) :
    ∃ r, selectCandidate f x = some r ∧ r ≠ 0 ∧ IsSquare (f.eval (r*x)) := by
  unfold selectCandidate
  cases h : List.find? _ _ with
  | none =>
    obtain ⟨r,hr,hn,hs⟩ := find_success J hg c hc x hx
    have hm := candidate_coverage hf (hg.2.1 0) c hc.1 r (List.mem_of_find?_eq_some hr)
    exact False.elim (List.find?_eq_none.mp h _ hm (decide_eq_true ⟨hn,hs⟩))
  | some r => exact ⟨r,rfl,by simpa using List.find?_some h⟩

/-- Even when the first success differs from the paper's, the recovered
output agrees exactly. The square root for the hidden point is arbitrary. -/
theorem accepted_value (J : Jacobian f) (hg : goodCurve b f J)
    (c : Fin (ell p) → ZMod p) (hc : coordinates J c)
    (root : ZMod p → ZMod p) (hr : ∀ z, IsSquare z → (root z)^2 = z)
    (x r y : ZMod p) (hn : r ≠ 0) (hy : y^2 = f.eval (r*x)) :
    let B := affine f 1 (root (f.eval 1)) (hr _ hc.2.2.1)
    Neg.neg ((restoreClass J B (affine f (r*x) y hy)).u.eval 0) / r = recover J B c root x := by
  let B := affine f 1 (root (f.eval 1)) (hr _ hc.2.2.1)
  have hB : generates J B := affine_generates J _ (hc.2.2.2.1 _ (hr _ hc.2.2.1))
  dsimp only
  rw [recover_correct J hg c hc root hr,restore_correct J hg B _ hB]
  simp [affine,hn]

#print axioms select_success
#print axioms accepted_value
end CDHDLog
