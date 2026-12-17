import ThetaProportions

/-! A chord meets the divisor just at its two branch points. A further point exists. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

def Generic (x : Plane) := D.Cut x ∧ ∀ i, ¬ D.Same x (pt c i)

variable {i j : Label} {x : Plane}
theorem chord_meet (hij : i ≠ j) (hx : D.Cut x) :
    D.ec i j x = 0 ↔ D.Same x (pt c i) ∨ D.Same x (pt c j) := by
  refine ⟨fun h => ?_,fun h => (D.ec_zero i j x).mpr ?_⟩
  · obtain ⟨k,hi,hj,_⟩ := other_label i j i j
    obtain ⟨l,hi',hj',hk',_⟩ := other_label i j k i
    have H : Apart i j k l := ⟨hij,hi.symm,hi'.symm,hj.symm,hj'.symm,hk'.symm⟩
    obtain ⟨r,hr,he⟩ := D.proportions H
    have hh := he x hx
    rw [h,zero_mul,eq_comm,mul_eq_zero] at hh
    rcases mul_eq_zero.mp (hh.resolve_left hr) with h₁|h₂
    · exact .inl (D.two_lines hij H.ik H.jk hx ((D.ec_zero _ _ _).mp h) ((D.ec_zero _ _ _).mp h₁))
    · rw [D.ec_swap] at h
      exact .inr (D.two_lines hij.symm H.jl H.il hx ((D.ec_zero _ _ _).mp h) ((D.ec_zero _ _ _).mp h₂))
  · exact h.elim (fun h => (h.zero _).mpr (D.pt_incident hij).1)
      (fun h => (h.zero _).mpr (D.pt_incident hij).2)

theorem cut_two (s t : Plane) (r : Res v) :
    ∃ x, D.Cut x ∧ D.K x s = r * D.K x t := by
  obtain ⟨x,hx,h⟩ := D.cut ![s,t] ![-1,r]
  simp [Fin.sum_univ_two,D.k_swap s x,D.k_swap t x] at h
  exact ⟨x,hx,by linear_combination h⟩

theorem generic : ∃ x, D.Generic x := by
  let : IsAlgClosed (Res v) := closed_residue _
  let s := chord c none (some 0)
  let t := chord c (some 1) (some 2)
  have he (i : Label) : D.K (pt c i) s ≠ 0 ∨ D.K (pt c i) t ≠ 0 := by
    unfold s t
    rw [D.pt_ne (by decide : (none : Label) ≠ some 0),
      D.pt_ne (by decide : (some 1 : Label) ≠ some 2)]
    exact (by decide : ∀ i : Label, (i ≠ none ∧ i ≠ some 0) ∨ (i ≠ some 1 ∧ i ≠ some 2)) i
  obtain ⟨r,hr⟩ := (Set.finite_range fun i => D.K (pt c i) s / D.K (pt c i) t).exists_notMem
  obtain ⟨x,hx,h⟩ := D.cut_two s t r
  refine ⟨x,hx,fun i hi => ?_⟩
  obtain ⟨k,hk,h'⟩ := hi
  rw [h',h',mul_left_comm r,mul_right_inj' hk] at h
  have ht : D.K (pt c i) t ≠ 0 := by
    intro ht
    rw [ht,mul_zero] at h
    exact (he i).elim (· h) (· ht)
  exact hr ⟨i,(div_eq_iff ht).mpr h⟩

variable {D}
theorem Generic.ne (h : D.Generic x) (hij : i ≠ j) : D.ec i j x ≠ 0 :=
  mt (D.chord_meet hij h.1).mp (not_or.mpr ⟨h.2 i,h.2 j⟩)

#print axioms chord_meet
#print axioms generic

end Normalized
end CDHDLog.HyperII.Series
