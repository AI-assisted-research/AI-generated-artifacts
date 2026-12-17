import CMTrace
import CMRoots

/-! The orientation of the two complex roots gives a positive element
for the prescribed p-adic place. The associated real form is positive
definite by a sum of squares. -/
noncomputable section
namespace CDHDLog.HyperII.Lattice
open Matrix
open scoped ComplexConjugate

theorem term_pos {q t : ℝ} (ht : t^2 < 4*q) (z : Fin 4 → ℝ) :
    0 ≤ traceTerm q t z ∧
    (traceTerm q t z = 0 → z 0+t*z 1 = 0 ∧ z 2+t*z 3 = 0) := by
  let r := z 0+t*z 1
  let s := z 2+t*z 3
  have he : 2*traceTerm q t z = (2*r+t*s)^2+(4*q-t^2)*s^2 := by
    change 2*(2*r^2 + 2*t*r*s + 2*q*s^2) = _
    ring
  have h₁ := sq_nonneg (2*r+t*s)
  have h₂ := mul_nonneg (sub_nonneg.mpr ht.le) (sq_nonneg s)
  refine ⟨by linarith,fun h => ?_⟩
  have hz : (4*q-t^2)*s^2 = 0 := by linarith
  have hs : s = 0 := by simpa using (mul_eq_zero.mp hz).resolve_left (sub_pos.mpr ht).ne'
  rw [hs] at he
  have hr : r = 0 := by nlinarith
  exact ⟨hr,hs⟩

theorem pos_of_traces {q t s : ℝ} (ht : t^2 < 4*q) (hs : s^2 < 4*q)
    (hne : s ≠ t) (z : Fin 4 → ℝ) (hz : z ≠ 0) :
    0 < z ⬝ᵥ (gram q (t+s) (t*s) *ᵥ z) := by
  rw [trace_formula]
  obtain ⟨h₁,h₁'⟩ := term_pos ht z
  obtain ⟨h₂,h₂'⟩ := term_pos hs z
  by_contra! h
  obtain ⟨ht₁,ht₂⟩ := h₁' (by linarith)
  obtain ⟨hs₁,hs₂⟩ := h₂' (by linarith)
  have aux (a b : ℝ) (he : a+t*b = 0) (hf : a+s*b = 0) : a = 0 ∧ b = 0 := by
    have hh : (s-t)*b = 0 := by linear_combination hf-he
    have hb := (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hne)
    exact ⟨by simpa [hb] using he,hb⟩
  obtain ⟨h₀,h₁⟩ := aux _ _ ht₁ hs₁
  obtain ⟨h₂,h₃⟩ := aux _ _ ht₂ hs₂
  apply hz
  funext i
  fin_cases i <;> assumption

variable {p : ℕ} [Fact p.Prime] {a b : ℤ}

theorem traces (c : CMRoots p a b) :
    let t := 2*(c.x:ℂ).re
    let s := 2*(c.u:ℂ).re
    t+s = a ∧ t*s = b ∧ t^2 < 4*p ∧ s^2 < 4*p ∧ s < t := by
  have hh : Quartet p a b (c.x:ℂ) (conj (c.x:ℂ)) (c.u:ℂ) (conj (c.u:ℂ)) := by
    rw [← c.first,← c.second]
    exact ⟨congrArg Subtype.val c.roots.xy,congrArg Subtype.val c.roots.uv,
      congrArg Subtype.val c.roots.sum,congrArg Subtype.val c.roots.prod⟩
  have ha := congrArg Complex.re hh.sum
  have hb := congrArg Complex.re hh.prod
  have hx := congrArg Complex.re hh.xy
  have hu := congrArg Complex.re hh.uv
  simp at ha hb hx hu
  dsimp only
  refine ⟨by linarith,by nlinarith,?_,?_,by linarith [c.ordered]⟩
  · nlinarith [sq_pos_of_pos c.upper]
  · nlinarith [sq_pos_of_neg c.lower]

theorem positive (c : CMRoots p a b) (z : Fin 4 → ℝ) (hz : z ≠ 0) :
    0 < z ⬝ᵥ ((((positiveElement (F p a b) (V p a b) a)ᵀ * L a).map
      (Int.cast : ℤ → ℝ)) *ᵥ z) := by
  obtain ⟨ha,hb,ht,hs,h⟩ := traces c
  rw [trace_matrix,cast_gram,← ha,← hb]
  exact pos_of_traces ht hs h.ne z hz

#print axioms positive
end CDHDLog.HyperII.Lattice
