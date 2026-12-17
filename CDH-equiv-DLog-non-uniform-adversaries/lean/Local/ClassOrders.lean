import ClassCoordinates
import QuinticLaw
import MachineProof

/-! Corollary 4 in the manuscript. This equivalent form of the remaining
realization input concerns only the distribution of class numbers for
squarefree quintics. It requires no group law or algorithm as input. -/
noncomputable section
namespace CDHDLog
open Divisor

def LPPClasses : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 8100 < p →
    ∃ excluded : Finset ℕ, excluded.card ≤ p ∧
      ∀ m : ℕ, (m : ℝ) ∈ interval ((p : ℝ)^2) → m ∉ excluded →
        ∃ (f : Pol p) (hf : f.natDegree = 5), Squarefree f ∧
          (let := domain hf; Nat.card (ClassGroup (Coord f)) = m)

theorem lpp_iff_classes : LPP ↔ LPPClasses := by
  constructor
  · intro lpp p inst hp
    obtain ⟨E,hE,h⟩ := lpp p hp
    refine ⟨E,hE,fun m hm he => ?_⟩
    obtain ⟨f,J,hf,hs,hj⟩ := h m hm he
    exact ⟨f,hf,hs,(card_class_group (by omega) hf hs J).symm.trans hj⟩
  · intro lpp p inst hp
    obtain ⟨E,hE,h⟩ := lpp p hp
    refine ⟨E,hE,fun m hm he => ?_⟩
    obtain ⟨f,hf,hs,hj⟩ := h m hm he
    let J := jacobian (by omega) hf hs
    exact ⟨f,J,hf,hs,(card_class_group (by omega) hf hs J).trans hj⟩

theorem theorem1_of_class_numbers (lpp : LPPClasses) : Theorem1 :=
  theorem1_of_lpp (lpp_iff_classes.mpr lpp)

#print axioms lpp_iff_classes
#print axioms theorem1_of_class_numbers
end CDHDLog
