import ThetaTiles
import ThetaDimension

/-! Projection onto the one-dimensional space in each argument. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

variable {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    {f : Plane → ℂ}

theorem Hol.halve (hf : Hol c 4 f) : Hol c 1 (fun x => f (half x)) := by
  apply hol_of_eq ((show Differentiable ℂ _ from hf).comp half_diff)
  intro x; simp [wt_half]

theorem Hol.tensor (hf : Hol c 1 f) (X : Quad) :
    Hol c 4 (fun x => phase (form c (total X) x) * Series.tensor f (X+diag x)) := by
  have H := (((hf.translate X.1.1).mul (hf.translate X.1.2)).mul
    (hf.translate X.2.1)).mul (hf.translate X.2.2)
  convert H using 1
  funext x
  simp only [move,pow_one,total,diag,quad,Series.tensor,Prod.fst_add,Prod.snd_add,
    form_add,phase_add,add_comm x]
  ring

theorem Level.hol_tile (hf : Level c 1 f) (l : Lat) (y z w : Plane) :
    Hol c 1 (fun x => tile c f l (quad x y z w)) := by
  let X := turn (quad 0 y z w) + diag (mid c l)
  have he : total X = lat c l + lat c l := by
    have H (U V : Quad) : total (U+V) = total U + total V := by
      simp only [total,Prod.fst_add,Prod.snd_add]; abel
    rw [show X = _ from rfl,H,turn_total]
    change 0+0+(mid c l + mid c l + mid c l + mid c l) = _
    rw [add_assoc (_+_) (mid c l),mid_plus,zero_add,zero_add]
  convert (hf.hol.tensor X).halve.const_mul (sign a l) using 1
  funext x
  rw [tile_def,he,form_add,form_half',add_halves,turn_split,add_right_comm _ (diag (half x))]
  change sign a l * phase (form c (lat c l) x) * tensor f (X + diag (half x)) = _
  rw [mul_assoc]

theorem Level.join_level (hf : Level c 1 f) (y z w : Plane) :
    Level c 1 (fun x => join c f (quad x y z w)) := by
  refine ⟨Hol.sum (g := fun u x => tile c f (lift2 u) (quad x y z w))
    (fun _ _ => hf.hol_tile _ _ _ _),fun x k => ?_⟩
  simpa [first,quad] using hf.join_period (quad x y z w) k

theorem Level.join_scalar (hf : Level c 1 f) (ho : ∀ z, f (-z) = -f z) (hn : f ≠ 0) :
    ∃ j : ℂ, ∀ X, join c f X = j * tensor f X := by
  obtain ⟨t,ht⟩ := Function.ne_iff.mp hn
  change f t ≠ 0 at ht
  have hs (x y z w : Plane) : join c f (quad y x w z) = join c f (quad x y z w) :=
    Finset.sum_congr rfl fun u _ => (hf.tile_symm ho (lift2 u) x y z w).1
  have ht' (x y z w : Plane) : join c f (quad z w x y) = join c f (quad x y z w) :=
    Finset.sum_congr rfl fun u _ => (hf.tile_symm ho (lift2 u) x y z w).2
  have H (x y z w : Plane) :
      join c f (quad x y z w) = f x / f t * join c f (quad t y z w) := by
    obtain ⟨r,hr⟩ := hf.proportional (hf.join_level y z w) hn
    rw [hr x,hr t]; field_simp
  refine ⟨join c f (quad t t t t) / f t^4,fun X => ?_⟩
  obtain ⟨⟨x,y⟩,z,w⟩ := X
  change join c f (quad x y z w) = _ * tensor f (quad x y z w)
  rw [H x,hs y t w z,H y,ht' w z t t,H w,hs z t t t,H z,tensor_quad]
  ring

#print axioms Level.join_scalar
end CDHDLog.HyperII.Series
