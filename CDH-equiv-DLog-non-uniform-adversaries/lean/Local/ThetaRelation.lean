import ThetaProjection
import ThetaOrthogonal

/-! The fourfold Riemann relation. The scalar is a unit at every odd prime. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

variable {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    {f : Plane → ℂ}

theorem Level.tensor_period (hf : Level c 1 f) (X : Quad) (l : Lat) :
    tensor f (X+first (lat c l)) =
    phase (form c X.1.1 (lat c l)) * sign a l * tensor f X := by
  simp [tensor,first,quad,hf.period,mul_assoc]

theorem Level.tile_twice (hf : Level c 1 f) (l m : Lat) (X : Quad) :
    (sign a l * phase (form c (lat c l) X.1.1)) *
      tile c f m (turn X + diag (mid c l)) =
    phase (alt a m l : ℤ) * (sign a m * phase (form c (lat c m) (turn X).1.1) *
      tensor f (X + diag (mid c m))) := by
  rw [tile_def,turn_add,turn_invol,show turn (diag (mid c l)) = first (lat c l)
    from turn_diag _,add_right_comm X,hf.tensor_period]
  rw [show (turn X+diag (mid c l)).1.1 = (turn X).1.1 + mid c l from rfl,
    show (X+diag (mid c m)).1.1 = X.1.1 + mid c m from rfl,form_add',form_add,
    form_swap c X.1.1,phase_add,phase_add,phase_neg]
  have h : phase (form c (lat c m) (mid c l)) * phase (form c (mid c m) (lat c l)) =
      phase (alt a m l : ℤ) := by
    rw [← phase_add,mid,mid,form_half',form_half,add_halves,form_lat]
  rw [← h]
  field_simp
  rw [sign_sq]; ring

theorem Level.join_square (hf : Level c 1 f) {j : ℂ}
    (hj : ∀ X, join c f X = j * tensor f X) (X : Quad) :
    j^2 * tensor f X = 16 * tensor f X := by
  rw [sq,mul_assoc,← hj,join,Finset.mul_sum]
  have he (l : Lat) :
      j * tile c f l X = ∑ t : T2, phase (alt a (lift2 t) l : ℤ) *
        (sign a (lift2 t) * phase (form c (lat c (lift2 t)) (turn X).1.1) *
        tensor f (X + diag (node c t))) := by
    rw [tile_def,mul_left_comm,← hj,join,Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => hf.tile_twice l _ X
  simp_rw [he]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,sum_alt]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro t _ ht; rw [ite_eq_right ht,zero_mul]
  · simp

theorem Level.riemann (hf : Level c 1 f) (ho : ∀ z, f (-z) = -f z) (hn : f ≠ 0) :
    ∃ j : ℂ, j^2 = 16 ∧ ∀ X, join c f X = j * tensor f X := by
  obtain ⟨j,hj⟩ := hf.join_scalar ho hn
  obtain ⟨t,ht⟩ := Function.ne_iff.mp hn
  change f t ≠ 0 at ht
  exact ⟨j,mul_right_cancel₀ (by simp [tensor,diag,quad,ht]) (hf.join_square hj (diag t)),hj⟩

#print axioms Level.riemann
end CDHDLog.HyperII.Series
