import ThetaBranches

/-! Any three distinct branch points span the plane of the theta divisor. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

variable {i j k : Label} {x : Plane}

theorem branch_span (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hx : D.Cut x) :
    ∃ r s t : Res v, ∀ w, D.K x w =
      r * D.K (pt c i) w + s * D.K (pt c j) w + t * D.K (pt c k) w := by
  obtain ⟨u,hu⟩ := D.k_some 0
  have hz : D.K (node c u) 0 ≠ 0 := by rw [D.k_swap]; exact neg_ne_zero.mpr hu
  obtain ⟨A,hA,hne⟩ := D.k_depend ![pt c i,pt c j,pt c k,node c u,x] (by simp)
  have he (w : Plane) : A 0*D.K (pt c i) w + A 1*D.K (pt c j) w + A 2*D.K (pt c k) w +
      A 3*D.K (node c u) w + A 4*D.K x w = 0 := by
    simpa [Fin.sum_univ_succ,← add_assoc] using hA w
  have h₃ : A 3 = 0 := by
    have hh := he 0
    rw [D.k_cut (D.pt_cut _),D.k_cut (D.pt_cut _),D.k_cut (D.pt_cut _),D.k_cut hx] at hh
    simpa [-k_zero,hz] using hh
  have h (w : Plane) : A 0*D.K (pt c i) w + A 1*D.K (pt c j) w + A 2*D.K (pt c k) w +
      A 4*D.K x w = 0 := by simpa [h₃] using he w
  have h₄ : A 4 ≠ 0 := by
    intro hn
    have h₀ : A 0 = 0 := by
      simpa [(D.pt_incident hjk).1,(D.pt_incident hjk).2,
        (D.pt_ne hjk i).mpr ⟨hij,hik⟩,hn] using h (chord c j k)
    have h₁ : A 1 = 0 := by
      simpa [h₀,(D.pt_incident hik).2,(D.pt_ne hik j).mpr ⟨hij.symm,hjk⟩,hn] using h (chord c i k)
    have h₂ : A 2 = 0 := by
      simpa [h₀,h₁,(D.pt_ne hij k).mpr ⟨hik.symm,hjk.symm⟩,hn] using h (chord c i j)
    obtain ⟨q,hq⟩ := hne
    fin_cases q <;> first | exact hq h₀ | exact hq h₁ | exact hq h₂ | exact hq h₃ | exact hq hn
  refine ⟨-A 0/A 4,-A 1/A 4,-A 2/A 4,fun w => ?_⟩
  field_simp
  linear_combination h w

theorem line_span (hij : i ≠ j) (hx : D.Cut x) (h : D.K x (chord c i j) = 0) :
    ∃ r s : Res v, ∀ w, D.K x w = r * D.K (pt c i) w + s * D.K (pt c j) w := by
  obtain ⟨k,hi,hj,_⟩ := other_label i j i j
  obtain ⟨r,s,t,H⟩ := D.branch_span hij hi.symm hj.symm hx
  have ht : t = 0 := by
    rw [H] at h
    simpa [(D.pt_incident hij).1,(D.pt_incident hij).2,(D.pt_ne hij k).mpr ⟨hi,hj⟩] using h
  exact ⟨r,s,fun w => by simpa [ht] using H w⟩

theorem two_lines (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hx : D.Cut x)
    (h : D.K x (chord c i j) = 0) (h' : D.K x (chord c i k) = 0) : D.Same x (pt c i) := by
  obtain ⟨r,s,H⟩ := D.line_span hij hx h
  have hs : s = 0 := by
    rw [H] at h'
    simpa [(D.pt_incident hik).1,(D.pt_ne hik j).mpr ⟨hij.symm,hjk⟩] using h'
  refine ⟨r,?_,fun w => by simpa [hs] using H w⟩
  obtain ⟨q,hq⟩ := D.k_some x
  intro hr
  simp [H,hr,hs] at hq

#print axioms two_lines

end Normalized
end CDHDLog.HyperII.Series
