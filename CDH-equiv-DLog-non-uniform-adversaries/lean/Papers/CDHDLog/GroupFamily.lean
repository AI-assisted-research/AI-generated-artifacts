import GroupForward
import GroupReverse
import WireFamily

/-! Polynomial-size ordinary circuit families in both directions.
All choices of nets precede the choice of a particular description. -/
noncomputable section
namespace CDHDLog.Circuits.Compiler
open scoped Classical
variable {F : Levels}

theorem components (h : Canonical F) (A : Family) (ha : plain A) :
    ∃ b : ℕ → ℕ, poly b ∧ (∀ n, (A n).cost ≤ b n) ∧
      ∀ n, Nonempty (Components (F n) (b n)) := by
  obtain ⟨M,I,E,hm,hi,he,ho⟩ := h.operations
  obtain ⟨V,hv,hv'⟩ := h.validation
  let b := fun n => (A n).cost + (M n).cost + (I n).cost + (E n).cost + (V n).cost
  refine ⟨b,plus (plus (plus (plus ha.1 hm.1) hi.1) he.1) hv.1,
    fun n => by unfold b; omega,fun n => ?_⟩
  exact ⟨⟨M n,I n,E n,V n,⟨hm.2 n,by unfold b; omega⟩,⟨hi.2 n,by unfold b; omega⟩,
    ⟨he.2 n,by unfold b; omega⟩,⟨hv.2 n,by unfold b; omega⟩,h.canonical n,ho n,hv' n⟩⟩

theorem poly_forward {l b k r c : ℕ → ℕ} (hl : poly l) (hb : poly b) (hk : poly k)
    (hr : poly r) (hc : poly c) :
    poly (fun i => forwardCost (l i) (b i) (k i) (r i) (c i)) := by
  unfold forwardCost boostedCost selectCost bucketCost Reader.work Nonuniform.rounds
    GroupOps.testCost Reader.trialCost GroupOps.compareCost GroupOps.voteCost
    GroupOps.shiftCost Reader.readCost GroupOps.correctionCost GroupOps.scalarCost
  repeat first | assumption | apply fixed | apply plus | apply times

theorem poly_reverse {l b r : ℕ → ℕ} (hl : poly l) (hb : poly b) (hr : poly r) :
    poly (fun i => reverseCost (l i) (b i) (r i)) := by
  unfold reverseCost selectCost scalingCost GroupOps.scalarCost
  repeat first | assumption | apply fixed | apply plus | apply times

theorem forward_net (fw : Forward) (h : Canonical F) (A : Family) (ha : plain A)
    (k : ℕ → ℕ) (hk : poly k) (hp : ∀ n, 0 < k n) :
    ∃ B : Family, plain B ∧ ∀ n d, 1 / (k n : ℝ) ≤ cdhSuccess (F n) d (A n) →
      ∀ a, logCorrect (F n) d (B n) a := by
  obtain ⟨D,hD,he⟩ := (corollary8 fw F h.toEfficient).1
  obtain ⟨b,hb,hc,hem⟩ := components h A ha
  choose B hB ht e using fun n =>
    (hem n).some.logarithm (A n) (ha.2 n) (hc n) (hp n) (D n) (he n)
  exact ⟨B,⟨smaller (poly_forward h.width hb hk h.orders hD) ht,hB⟩,e⟩

theorem reverse_net (h : Canonical F) (A : Family) (ha : plain A) :
    ∃ B : Family, plain B ∧ ∀ n d, logSuccess (F n) d (A n) ≤ cdhSuccess (F n) d (B n) := by
  obtain ⟨b,hb,hc,hem⟩ := components h A ha
  choose B hB ht e using fun n => (hem n).some.reverse_log (A n) (ha.2 n) (hc n)
  exact ⟨B,⟨smaller (poly_reverse h.width hb h.orders) ht,hB⟩,e⟩

#print axioms forward_net
#print axioms reverse_net
end CDHDLog.Circuits.Compiler
