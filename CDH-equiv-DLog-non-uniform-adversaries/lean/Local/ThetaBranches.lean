import ThetaFibers

/-! Incidence of the six branch points and the fifteen joining lines. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

def pt (c : CMRoots p a b) (i : Label) := node c (mark i)
def chord (c : CMRoots p a b) (i j : Label) := node c (edge i j)

@[simp] theorem pt_origin (c : CMRoots p a b) : pt c none = 0 := by simp [pt]
@[simp] theorem chord_none (c : CMRoots p a b) (i : Label) : chord c none i = pt c i := by
  simp [pt,chord]

@[simp] theorem pt_cut (i : Label) : D.Cut (pt c i) := (D.cut_node _).mpr (mark_color i)

variable {i j k l : Label} {x : Plane}

theorem pt_ne (hij : i ≠ j) (k : Label) :
    D.K (pt c k) (chord c i j) ≠ 0 ↔ k ≠ i ∧ k ≠ j :=
  (D.k_nodes _ _).trans (edge_incidence i j k hij)

theorem pt_incident (hij : i ≠ j) :
    D.K (pt c i) (chord c i j) = 0 ∧ D.K (pt c j) (chord c i j) = 0 := by
  constructor <;> apply not_ne_iff.mp <;> rw [D.pt_ne hij] <;> simp

theorem pt_same (i j : Label) : D.Same (pt c i) (pt c j) ↔ i = j := by
  refine ⟨fun h => ?_,fun h => h ▸ D.same_refl _⟩
  by_contra hn
  obtain ⟨k,hi,hj,_⟩ := other_label i j i j
  exact ((D.pt_ne hi.symm j).mpr ⟨Ne.symm hn,hj.symm⟩)
    ((h.zero _).mp (D.pt_incident hi.symm).1)

theorem pt_zero (i : Label) : pt c i ∈ D.null ↔ i = none := by
  simpa only [pt_origin,D.mem_null] using D.pt_same i none

theorem pt_two (i : Label) : pt c i + pt c i ∈ D.null := by
  rw [pt,node,mid_plus]
  apply D.lat_mem

theorem same_pt (x : Plane) (i : Label) : D.Same x (pt c i) ↔ x - pt c i ∈ D.null := by
  rw [D.same_iff]
  refine ⟨fun h => h.elim id fun hh => ?_,Or.inl⟩
  simpa using D.null.sub_mem hh (D.pt_two i)

theorem branch_two (hx : D.Cut x) : x+x ∈ D.null ↔ ∃ i, D.Same x (pt c i) := by
  constructor
  · intro h
    obtain ⟨t,ht⟩ := D.two_node h
    have hh := (D.same_iff x _).mpr (.inr ht)
    obtain ⟨i,rfl⟩ := odd_labels t ((D.cut_node _).mp (hh.cut.mp hx))
    exact ⟨i,hh⟩
  · rintro ⟨i,hi⟩
    have h := (D.same_pt _ _).mp hi
    have hh := D.null.add_mem (D.null.add_mem h h) (D.pt_two i)
    rwa [show x - pt c i + (x-pt c i) + (pt c i + pt c i) = x+x by abel] at hh

#print axioms branch_two

end Normalized
end CDHDLog.HyperII.Series
