import ThetaLabels
import ThetaRank

/-! A frame for the four-dimensional Kummer coordinates. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

def Cut (x : Plane) := D.th x = 0

@[simp] theorem cut_zero : D.Cut 0 := D.th_zero
@[simp] theorem cut_neg {x : Plane} : D.Cut (-x) ↔ D.Cut x := by simp [Cut]
@[simp] theorem cut_node (u : T2) : D.Cut (node c u) ↔ color u = 0 := by
  apply not_iff_not.mp
  change D.th (node c u) ≠ 0 ↔ color u ≠ 0
  rw [D.th_node]
  exact ⟨fun h => by rw [h]; decide,fun h => (color_cases u).resolve_left h⟩

theorem k_cut {x : Plane} (hx : D.Cut x) : D.K x 0 = 0 := by rw [D.k_zero,show D.th x = 0 from hx]; simp
theorem cut_k {x : Plane} (hx : D.Cut x) : D.K 0 x = 0 := by rw [D.k_swap,D.k_cut hx,neg_zero]
theorem cut_iff (x : Plane) : D.Cut x ↔ D.K x 0 = 0 := by simp [Cut]

theorem four_indep {x y z : Plane} (hx : D.Cut x) (hy : D.Cut y)
    (hxy : D.K x y ≠ 0) (hz : D.K z 0 ≠ 0) (a b d e : Res v)
    (h : ∀ t, a*D.K 0 t+b*D.K x t+d*D.K y t+e*D.K z t = 0) :
    a = 0 ∧ b = 0 ∧ d = 0 ∧ e = 0 := by
  have he : e = 0 := by
    have hh := h 0
    rw [D.k_self,D.k_cut hx,D.k_cut hy] at hh
    simpa [-k_zero,hz] using hh
  subst e
  have hd : d = 0 := by
    have hh := h x
    rw [D.cut_k hx,D.k_self,D.k_swap y] at hh
    simpa [hxy] using hh
  subst d
  have hb : b = 0 := by
    have hh := h y
    rw [D.cut_k hy] at hh
    simpa [hxy] using hh
  subst b
  have hh := h z
  rw [D.k_swap 0] at hh
  simpa [-k_zero,hz] using hh

theorem four_span {x y z : Plane} (hx : D.Cut x) (hy : D.Cut y)
    (hxy : D.K x y ≠ 0) (hz : D.K z 0 ≠ 0) (w : Plane) :
    ∃ a b d e : Res v, ∀ t, D.K w t = a*D.K 0 t+b*D.K x t+d*D.K y t+e*D.K z t := by
  obtain ⟨A,hA,hne⟩ := D.k_depend ![0,x,y,z,w] (by simp)
  have he (t : Plane) : A 0*D.K 0 t + A 1*D.K x t + A 2*D.K y t +
      A 3*D.K z t + A 4*D.K w t = 0 := by
    simpa [Fin.sum_univ_succ,← add_assoc] using hA t
  have h₄ : A 4 ≠ 0 := by
    intro hn
    obtain ⟨h₀,h₁,h₂,h₃⟩ := D.four_indep hx hy hxy hz (A 0) (A 1) (A 2) (A 3)
      (fun t => by simpa [hn] using he t)
    obtain ⟨i,hi⟩ := hne
    fin_cases i <;> first | exact hi h₀ | exact hi h₁ | exact hi h₂ | exact hi h₃ | exact hi hn
  refine ⟨-A 0/A 4,-A 1/A 4,-A 2/A 4,-A 3/A 4,fun t => ?_⟩
  field_simp
  linear_combination he t

theorem plane_span {x y : Plane} (hx : D.Cut x) (hy : D.Cut y) (hxy : D.K x y ≠ 0)
    {w : Plane} (hw : D.Cut w) :
    ∃ a b d : Res v, ∀ t, D.K w t = a*D.K 0 t + b*D.K x t + d*D.K y t := by
  obtain ⟨u,hu⟩ := D.k_some 0
  have hz : D.K (node c u) 0 ≠ 0 := by rw [D.k_swap]; exact neg_ne_zero.mpr hu
  obtain ⟨a,b,d,e,h⟩ := D.four_span hx hy hxy hz w
  have he : e = 0 := by
    have hh := (h 0).symm
    rw [D.k_cut hw,D.k_cut hx,D.k_cut hy,D.k_self] at hh
    simpa [-k_zero,hz] using hh
  exact ⟨a,b,d,fun t => by simpa [he] using h t⟩

#print axioms four_span

end Normalized
end CDHDLog.HyperII.Series
