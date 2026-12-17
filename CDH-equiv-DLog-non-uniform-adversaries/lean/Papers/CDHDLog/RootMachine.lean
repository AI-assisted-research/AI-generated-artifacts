import RootSchedule

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5.1. A fixed loop for the complete hidden square root with a public
nonsquare. A valid curve has no affine root, so v is nonzero.
-/
noncomputable section
namespace CDHDLog.Machine.RootCode
open Bank Implicit

variable {p : ℕ} [Fact p.Prime] (P : Presentation p)

def steps (p : ℕ) := (ell p ^ 2 + 2 * ell p + 1) * (cost * ell p + 2) + 1
def calls (p : ℕ) := (ell p ^ 2 + 2 * ell p + 1) * (cost * ell p)

theorem root_machine (hp : 2 < p) (ξ v : ZMod p) (hξ : ¬IsSquare ξ)
    (hv : v ≠ 0) (hs : IsSquare v) {code : Program} {i j : ℕ}
    (h : At code i (loop action j i)) (tail aux : List P.G)
    (bits : Tape → List Bool) (q : ℕ) :
    ∃ (e : Fin 5 → ZMod p), e 3 ^ 2 = v ∧ P.label (e 3) = (sqrtLabel P ξ (P.label v)).1 ∧
      ∃ (tail' : List P.G), ∃ t ≤ steps p, ∃ d ≤ calls p,
        run P .forward code (state P (slots (init ξ v)) tail aux bits (schedule p) i q) t =
          some (state P e tail' aux bits [] j (q+d)) := by
  obtain ⟨tail',t,ht,d,hd,hr⟩ :=
    loop_correct P slots next (action_update P hp) h tail aux bits (schedule p) (init ξ v) q
  obtain ⟨r,he,hr',_⟩ := sqrt_spec P ξ hξ v hs
  have he' := scheduled P ξ v hv
  refine ⟨_,?_,he',tail',t,ht.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (schedule_length p)) 1),d,hd.trans
    (Nat.mul_le_mul_right _ (schedule_length p)),hr⟩
  rw [P.label.injective (he'.trans he),hr']

theorem query_bound (p : ℕ) [Fact p.Prime] : calls p ≤ 4 * cost * ell p ^ 3 := by
  have h : 0 < ell p := Nat.clog_pos (by decide) (Fact.out : p.Prime).one_lt
  calc
    _ ≤ 4 * ell p ^ 2 * (cost * ell p) := Nat.mul_le_mul_right _ (by nlinarith)
    _ = _ := by ring

#print axioms root_machine
end CDHDLog.Machine.RootCode
