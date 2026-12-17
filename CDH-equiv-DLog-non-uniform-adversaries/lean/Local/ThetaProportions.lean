import ThetaPairRank

/-! The three pairings of four branch points give proportional products on the curve. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

def ec (i j : Label) := D.coord (edge i j)

variable {i j k l : Label} {x : Plane}

theorem ec_swap (i j : Label) (x : Plane) : D.ec i j x = D.ec j i x := by rw [ec,edge_swap]; rfl

theorem ec_pt (hij : i ≠ j) (k : Label) :
    D.ec i j (pt c k) ≠ 0 ↔ k ≠ i ∧ k ≠ j :=
  (D.coord_ne _ _).trans (D.pt_ne hij _)

theorem ec_zero (i j : Label) (x : Plane) :
    D.ec i j x = 0 ↔ D.K x (chord c i j) = 0 := not_iff_not.mp (D.coord_ne _ _)

theorem pairAt_edges (i j k l : Label) (x : Plane) :
    D.pairAt (edge i j + edge k l) (edge i j) x = D.ec i j x * D.ec k l x := by
  rw [pairAt,add_right_comm,CharTwo.add_self_eq_zero,zero_add]; rfl

theorem pairAt_cross (i j k l : Label) (x : Plane) :
    D.pairAt (edge i j + edge k l) (edge i k) x = D.ec i k x * D.ec j l x := by
  rw [show edge i j+edge k l=edge i k+edge j l from add_add_add_comm _ _ _ _,D.pairAt_edges]

theorem proportions (h : Apart i j k l) :
    ∃ r : Res v, r ≠ 0 ∧ ∀ x, D.Cut x →
      D.ec i j x * D.ec k l x = r * (D.ec i k x * D.ec j l x) := by
  have ht := h.cross.orthogonal
  rw [show edge i k+edge j l=edge i j+edge k l from add_add_add_comm _ _ _ _] at ht
  obtain ⟨a,b,e,H,hn⟩ := D.pairAt_twice h.nonzero h.orthogonal ht
  let d := edge i j+edge k l
  have hh (x : Plane) (hx : D.Cut x) :
      b * (D.ec i j x * D.ec k l x) + e * (D.ec i k x * D.ec j l x) = 0 := by
    have hu := H x
    rw [D.pairAt_edges,D.pairAt_cross,pairAt,D.coord_zero,show D.th x = 0 from hx,
      zero_mul,mul_zero,zero_add] at hu
    exact hu
  obtain ⟨m,hi,hj,hk,hl⟩ := other_label i j k l
  have he : b ≠ 0 ∨ e ≠ 0 := by
    obtain ⟨w,hw⟩ := D.pairAt_some d 0
    by_contra! h'
    have ha := hn.resolve_right (not_or.mpr ⟨not_not.mpr h'.1,not_not.mpr h'.2⟩)
    have h₀ := H w
    rw [h'.1,h'.2,zero_mul,zero_mul,add_zero,add_zero] at h₀
    exact mul_ne_zero ha hw h₀
  have hm := hh (pt c m) (D.pt_cut m)
  have hn₁ := mul_ne_zero ((D.ec_pt h.ij _).mpr ⟨hi,hj⟩) ((D.ec_pt h.kl _).mpr ⟨hk,hl⟩)
  have hn₂ := mul_ne_zero ((D.ec_pt h.ik _).mpr ⟨hi,hk⟩) ((D.ec_pt h.jl _).mpr ⟨hj,hl⟩)
  have hb : b ≠ 0 := by
    intro hb; rw [hb,zero_mul,zero_add] at hm
    exact mul_ne_zero (he.resolve_left (not_not.mpr hb)) hn₂ hm
  have he' : e ≠ 0 := by
    intro he'; rw [he',zero_mul,add_zero] at hm
    exact mul_ne_zero hb hn₁ hm
  refine ⟨_,div_ne_zero (neg_ne_zero.mpr he') hb,fun x hx => ?_⟩
  field_simp
  linear_combination hh x hx

#print axioms proportions

end Normalized
end CDHDLog.HyperII.Series
