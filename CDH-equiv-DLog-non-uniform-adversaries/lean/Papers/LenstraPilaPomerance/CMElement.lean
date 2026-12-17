import CMEmbedding

/-! Compatibility of the integral positive element with the two
complex eigenrows for the selected p-adic embedding. -/
noncomputable section
namespace CDHDLog.HyperII.Lattice
open Matrix

def positiveAt (f v : M) (a : ℤ) (x y : ℂ) : Prop :=
  ∃ e : Fin 4 → ℂ, e ≠ 0 ∧ e ᵥ* f.map (Int.cast : ℤ → ℂ) = x • e ∧
    e ᵥ* v.map (Int.cast : ℤ → ℂ) = y • e ∧
    ∃ z : ℂ, PositiveImaginary z ∧
      e ᵥ* (positiveElement f v a).map (Int.cast : ℤ → ℂ) = z • e

theorem positiveAt_of_embedding {f v : M} {x y : ℂ} {a : ℤ} (he : embedding f v x y)
    (hz : PositiveImaginary (value a x y)) : positiveAt f v a x y := by
  obtain ⟨e,hn,h₁,h₂⟩ := he
  refine ⟨e,hn,h₁,h₂,value a x y,hz,?_⟩
  let i := Int.castRingHom ℂ
  change e ᵥ* (positiveElement f v a).map i = _
  change e ᵥ* f.map i = _ at h₁
  change e ᵥ* v.map i = _ at h₂
  rw [positiveElement,Matrix.map_mul,Matrix.map_sub i (map_sub i),
    Matrix.map_sub i (map_sub i),Matrix.map_smul i 2 (by intro; simp),
    Matrix.map_smul i a (by intro; simp),Matrix.map_add i (map_add i),
    Matrix.map_one i (map_zero i) (map_one i),
    ← vecMul_vecMul,vecMul_sub (f.map i),h₁,h₂,← sub_smul,smul_vecMul,
    vecMul_sub,vecMul_smul,vecMul_smul,vecMul_add,h₁,h₂,vecMul_one]
  funext j
  simp [value]
  ring

#print axioms positiveAt_of_embedding
end CDHDLog.HyperII.Lattice
