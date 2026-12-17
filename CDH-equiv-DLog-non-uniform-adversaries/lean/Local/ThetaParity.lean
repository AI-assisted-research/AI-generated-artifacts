import ThetaOrthogonal

/-! The two five-element orbits of even characteristics and the six odd ones. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

def rot : T2 → T2 := forward 1 1 1
def color (t : T2) := refinement 1 t

def sideA : T2 := ((1,0),(0,0))
def sideB : T2 := ((0,1),(0,0))

def visits (u t : T2) := t = u ∨ t = rot u ∨ t = rot (rot u) ∨
    t = rot (rot (rot u)) ∨ t = rot (rot (rot (rot u)))

instance (u t : T2) : Decidable (visits u t) := by unfold visits; infer_instance

@[simp] theorem rot_zero : rot 0 = 0 := by decide
@[simp] theorem color_zero : color 0 = 0 := by decide
@[simp] theorem rot_add (u t : T2) : rot (u+t) = rot u + rot t := by
  ext <;> simp [rot,forward,tr] <;> ring
@[simp] theorem rot_color : ∀ t, color (rot t) = color t := by decide
theorem rot_five : ∀ t, rot (rot (rot (rot (rot t)))) = t := by decide
theorem rot_fixed : ∀ t, rot t = t → t = 0 := by decide

theorem color_cases : ∀ t, color t = 0 ∨ color t = 1 := by decide
theorem sides : ∀ t, color t = 1 ↔ visits sideA t ∨ visits sideB t := by decide

theorem sideA_pair : ∀ t, visits sideA t → visits sideA (sideA + rot sideA + t) →
    t = sideA ∨ t = rot sideA := by decide

theorem sideB_pair : ∀ t, visits sideB t → visits sideB (sideB + rot sideB + t) →
    t = sideB ∨ t = rot sideB := by decide

theorem even_cover : ∀ t : T2, ∃ u : T2, color u = 1 ∧ color (t+u) = 1 := by decide

theorem visits_iff {P : T2 → Prop} (hp : ∀ t, P (rot t) ↔ P t) {u t : T2}
    (h : visits u t) : P t ↔ P u := by
  rcases h with rfl|rfl|rfl|rfl|rfl <;> simp [hp]

theorem two_orbits {P : T2 → Prop} (he : ∃ t, P t) (hp : ∀ t, P (rot t) ↔ P t)
    (hc : ∀ t, P t → color t = 1)
    (hh : ∀ u, P u → u ≠ rot u →
      (∀ t, P t → P (u+rot u+t) → t = u ∨ t = rot u) → False) :
    ∀ t, color t = 1 → P t := by
  have H (u : T2) (hu : P u) (hv : u ≠ rot u)
      (hs : ∀ t, visits u t → visits u (u+rot u+t) → t = u ∨ t = rot u) :
      ∃ s, P s ∧ ¬visits u s := by
    by_contra! h
    exact hh u hu hv (fun t ht ht' => hs t (h _ ht) (h _ ht'))
  have h : P sideA ∨ P sideB := by
    obtain ⟨t,ht⟩ := he
    exact ((sides t).mp (hc t ht)).imp
      (fun h => (visits_iff hp h).mp ht) (fun h => (visits_iff hp h).mp ht)
  have hA : P sideA := by
    refine h.elim id fun hb => ?_
    obtain ⟨s,hs,hs'⟩ := H sideB hb (by decide) sideB_pair
    exact (visits_iff hp (((sides s).mp (hc s hs)).resolve_right hs')).mp hs
  obtain ⟨s,hs,hs'⟩ := H sideA hA (by decide) sideA_pair
  have hB := (visits_iff hp (((sides s).mp (hc s hs)).resolve_left hs')).mp hs
  exact fun t ht => ((sides t).mp ht).elim
    (fun h => (visits_iff hp h).mpr hA) (fun h => (visits_iff hp h).mpr hB)

#print axioms two_orbits
end CDHDLog.HyperII.Series
