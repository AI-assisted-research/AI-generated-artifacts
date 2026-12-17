import ThetaMean

/-! Complex displacement of the mean along a horizontal period plane. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

variable {p : ℕ} [Fact p.Prime] {a b : ℤ} (c : CMRoots p a b)

def axis (m : Z) := hor c (castZ m)

theorem split_hor (x y : ℝ) :
    hor c (x,y) = (x:ℂ) • axis c (1,0) + (y:ℂ) • axis c (0,1) := by
  ext1 <;> simp [axis,hor,castZ,ev] <;> ring

theorem span_axes (z : Plane) :
    ∃ x y : ℂ, z = x • axis c (1,0) + y • axis c (0,1) := by
  let y := (z.1-z.2) / ((left c:ℂ)-right c)
  have he : (left c:ℂ)-right c ≠ 0 := by
    rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (gap_pos c).ne'
  refine ⟨z.2 - y*right c,y,?_⟩
  ext1 <;> simp [axis,hor,castZ,ev]
  · unfold y; field_simp; ring

variable {c} {g : Plane → ℂ}

theorem shift_line (hg : Differentiable ℂ g) {v : Plane} (hp : ∀ x, g (x+v) = g x)
    (u : Plane) (t : ℂ) :
    (∫ x : ℝ in 0..1, g (u + t • v + (x:ℂ) • v)) =
      ∫ x : ℝ in 0..1, g (u + (x:ℂ) • v) := by
  have hh : Differentiable ℂ (fun s : ℂ => g (u+s • v)) := hg.comp (by fun_prop)
  have h : Function.Periodic (fun s : ℂ => g (u+s • v)) 1 := by
    intro x; simp only [add_smul,one_smul,← add_assoc,hp]
  simpa only [add_smul,← add_assoc] using mean_shift hh h t

theorem avg_contour (hg : Differentiable ℂ g)
    (hp : ∀ x m, g (x+axis c m) = g x) (w z : Plane) :
    avg (fun q => g (w+z+hor c q)) = avg (fun q => g (w+hor c q)) := by
  have hc (v : Plane) : Continuous (fun q => g (v+hor c q)) :=
    hg.continuous.comp (continuous_const.add (hor c).continuous_of_finiteDimensional)
  have h₁ (u : Plane) (t : ℂ) :
      avg (fun q => g (u+t • axis c (1,0)+hor c q)) = avg (fun q => g (u+hor c q)) := by
    rw [avg_swap (hc _),avg_swap (hc _)]
    simp_rw [split_hor,← add_assoc]
    have he (y : ℝ) := shift_line hg (fun x => hp x (1,0))
      (u+(y:ℂ) • axis c (0,1)) t
    simp_rw [add_right_comm u ((_:ℂ) • axis c (0,1)) (t • _),
      add_right_comm _ ((_:ℂ) • axis c (0,1)) ((_:ℂ) • axis c (1,0))] at he
    simp_rw [he]
  have h₂ (u : Plane) (t : ℂ) :
      avg (fun q => g (u+t • axis c (0,1)+hor c q)) = avg (fun q => g (u+hor c q)) := by
    rw [avg_eq (hc _),avg_eq (hc _)]
    simp_rw [split_hor,← add_assoc,add_right_comm u (t • _),
      shift_line hg (fun x => hp x (0,1))]
  obtain ⟨x,y,rfl⟩ := span_axes c z
  simp_rw [← add_assoc,h₂,h₁]

#print axioms avg_contour
end CDHDLog.HyperII.Series
