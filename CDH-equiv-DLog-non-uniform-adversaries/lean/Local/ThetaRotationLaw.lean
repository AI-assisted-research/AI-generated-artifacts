import ThetaOrdinateQuotient

/-! Frobenius rotates the coordinates of the finite branch points. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

variable {i j : Five} {x : Plane}

theorem same_f {x y : Plane} : D.Same (frob c x) (frob c y) ↔ D.Same x y := by
  constructor
  · intro h
    obtain ⟨k,hk,h⟩ := h
    obtain ⟨r,hr,he⟩ := D.k_f
    let : IsAlgClosed (Res v) := closed_residue _
    let : CharP (Res v) p := D.charP
    obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq k (Fact.out : p.Prime).pos
    have hn : u ≠ 0 := by
      intro he'; rw [← hu,he',zero_pow (Fact.out : p.Prime).ne_zero] at hk; contradiction
    refine ⟨u,hn,fun w => ?_⟩
    apply (frobenius (Res v) p).injective
    change D.K x w ^ p = _ ^ p
    have hh := h (frob c w)
    rw [he,he,mul_left_comm k,mul_right_inj' hr] at hh
    rw [hh,mul_pow,hu]
  · intro h
    rw [D.same_iff] at h ⊢
    rw [← map_sub,← map_add]
    exact h.imp D.null_f D.null_f

@[simp] theorem null_f_iff (x : Plane) : frob c x ∈ D.null ↔ x ∈ D.null := by
  simpa only [map_zero,D.mem_null] using D.same_f (x:=x) (y:=0)

@[simp] theorem cut_f (x : Plane) : D.Cut (frob c x) ↔ D.Cut x := by
  obtain ⟨r,hr,h⟩ := D.th_f
  simp [Cut,h,hr,(Fact.out : p.Prime).ne_zero]
@[simp] theorem affine_f (x : Plane) : D.Affine (frob c x) ↔ D.Affine x := by simp [Affine]

theorem valE_f {m n r s : Label} (h : m ≠ n) (h' : r ≠ s)
    (hu : edge r s = rot (edge m n)) :
    ∃ k : Res v, k ≠ 0 ∧ ∀ x, D.valE r s (frob c x) = k * D.valE m n x ^ p := by
  obtain ⟨a,ha,he⟩ := D.coord_f (edge m n)
  have hn := D.generic_base.ne h
  have hn' := D.generic_base.ne h'
  refine ⟨_,div_ne_zero (mul_ne_zero ha (pow_ne_zero p hn)) hn',fun x => ?_⟩
  rw [valE,show D.ec r s (frob c x) = a * D.ec m n x ^ p by rw [ec,hu,he]; rfl,
    valE,div_pow]
  field_simp

theorem finite_f (hij : i ≠ j) : ∃ k : Res v, k ≠ 0 ∧ ∀ x,
    D.valE (some (i+1)) (some (j+1)) (frob c x) = k * D.valE (some i) (some j) x ^ p := by
  apply D.valE_f (mt Option.some.inj hij) (mt Option.some.inj (mt add_right_cancel hij))
  simp [edge]

theorem inf_f (i : Five) : ∃ k : Res v, k ≠ 0 ∧ ∀ x,
    D.valE none (some (i+1)) (frob c x) = k * D.valE none (some i) x ^ p := by
  apply D.valE_f (by simp) (by simp)
  simp

theorem piece_f (hij : i ≠ j) : ∃ k : Res v, k ≠ 0 ∧ ∀ x,
    D.piece (i+1) (j+1) (frob c x) = k * D.piece i j x ^ p := by
  obtain ⟨a,ha,h₁⟩ := D.finite_f hij
  obtain ⟨b,hb,h₂⟩ := D.inf_f i
  exact ⟨_,div_ne_zero ha hb,fun x => by
    rw [piece,h₁,h₂,piece,div_pow,div_mul_div_comm]⟩

#print axioms piece_f

end Normalized
end CDHDLog.HyperII.Series
