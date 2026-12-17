import ThetaRotation

/-! The summands of the fourfold theta relation. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

variable {p : ℕ} [Fact p.Prime] {a b : ℤ} (c : CMRoots p a b)

def tile (f : Plane → ℂ) (l : Lat) (X : Quad) :=
  sign a l * tensor (shifted c l f) (turn X)

def join (f : Plane → ℂ) (X : Quad) := ∑ u : T2, tile c f (lift2 u) X

theorem tensor_move (f : Plane → ℂ) (t : Plane) (X : Quad) :
    tensor (move c 1 t f) X = phase (form c t (total X)) * tensor f (X+diag t) := by
  simp only [tensor,total,move,form_add',phase_add,pow_one,diag,quad,Prod.fst_add,Prod.snd_add]
  ring

theorem tile_def (f : Plane → ℂ) (l : Lat) (X : Quad) :
    tile c f l X = sign a l * phase (form c (lat c l) X.1.1) *
      tensor f (turn X + diag (mid c l)) := by
  rw [tile,shifted,tensor_move,turn_total,form_add',← form_add,mid_plus,mul_assoc]

theorem tile_shift (f : Plane → ℂ) (l k : Lat) (X : Quad) :
    tile c f l (X+first (lat c k)) =
    phase (form c X.1.1 (lat c k)) * sign a k * tile c f (l+k) X := by
  rw [tile_def,tile_def,turn_add,turn_first,mid_add,diag_add,
    show (X+first (lat c k)).1.1 = X.1.1 + lat c k from rfl,sign_add,
    form_add',form_lat,map_add,form_add,form_swap c (lat c k) X.1.1,
    phase_add,phase_add,phase_neg]
  rw [add_assoc,add_comm (diag (half (lat c k)))]
  unfold mid
  have he := sign_sq a k
  field_simp
  rw [he]; ring

variable {c} {f : Plane → ℂ}

theorem Level.tile_congr (hf : Level c 1 f) {l m : Lat}
    (h : parity l = parity m) (X : Quad) : tile c f l X = tile c f m X := by
  obtain ⟨r,hr,he⟩ := hf.shift_congr h
  rw [tile,tile,sign_congr h,he]
  congr 1
  unfold tensor
  linear_combination (shifted c m f (turn X).1.1 * shifted c m f (turn X).1.2 *
    shifted c m f (turn X).2.1 * shifted c m f (turn X).2.2) * hr

theorem Level.join_period (hf : Level c 1 f) (X : Quad) (k : Lat) :
    join c f (X+first (lat c k)) =
      phase (form c X.1.1 (lat c k)) * sign a k * join c f X := by
  rw [join,join]
  simp_rw [tile_shift,← Finset.mul_sum]
  congr 1
  rw [← Equiv.sum_comp (Equiv.addRight (parity k)) (fun u : T2 => tile c f (lift2 u) X)]
  exact Finset.sum_congr rfl fun u _ => hf.tile_congr (by simp) X

theorem Level.tile_symm (hf : Level c 1 f) (ho : ∀ z, f (-z) = -f z)
    (l : Lat) (x y z w : Plane) :
    tile c f l (quad y x w z) = tile c f l (quad x y z w) ∧
    tile c f l (quad z w x y) = tile c f l (quad x y z w) := by
  simp only [tile,turn_swap₁ x y z w,turn_swap₂ x y z w,tensor_quad,hf.half_parity ho]
  generalize turn (quad x y z w) = X
  unfold tensor
  have he := sign_sq a l
  constructor <;> congr 1 <;> linear_combination
    (shifted c l f X.1.1 * shifted c l f X.1.2 *
    shifted c l f X.2.1 * shifted c l f X.2.2) * he

#print axioms Level.tile_symm
end CDHDLog.HyperII.Series
