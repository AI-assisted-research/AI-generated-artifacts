import ThetaCount

/-! Pair sums from intersections of a curve with its translates.
When both fixed groups have odd cardinality, an upper bound on the
number of *distinct* intersection points suffices. No local intersection
multiplicity hypothesis at a tangency is needed. -/
noncomputable section
namespace CDHDLog.HyperII.Theta
variable {C A : Type} [AddCommGroup A]

def meets (u : C → A) (g : A) (x : C) : Prop := ∃ y, u x = g + u y

structure Divisor (bar : C → C) (A : Type) [AddCommGroup A] where
  u : C → A
  inj : Function.Injective u
  κ : A
  reflect : ∀ x, u (bar x) = κ - u x
  meets_all : ∀ g : A, g ≠ 0 → ∃ x, meets u g x
  bound : ∀ g : A, g ≠ 0 → ∀ x y z, meets u g x → meets u g y → meets u g z →
    x ≠ y → z = x ∨ z = y

namespace Divisor
variable {bar : C → C} (D : Divisor bar A)

def plus (x y : C) := D.u x + D.u y - D.κ

theorem swap (x y : C) : D.plus x y = D.plus y x := by simp [plus,add_comm]
theorem through (x y : C) : meets D.u (D.plus x y) x :=
  ⟨bar y,by rw [D.reflect,plus]; abel⟩

theorem separated {x y z w : C} (e : D.plus x y = D.plus z w)
    (hx : x ≠ z) (hw : x ≠ w) (hg : D.plus x y ≠ 0) : z = w := by
  by_contra hn
  rw [e] at hg
  have ht := D.through x y
  rw [e] at ht
  have ht' := D.through w z
  rw [D.swap] at ht'
  exact (D.bound _ hg z w x (D.through z w) ht' ht hn).elim hx hw

theorem diagonal {x z : C} (h : D.plus x x ≠ -D.plus x x)
    (e : D.plus x x = D.plus z z) : x = z := by
  by_contra hn
  have hd : D.u x + D.u x = D.u z + D.u z := sub_left_inj.mp e
  let t := D.u x - D.u z
  have ht : t ≠ 0 := sub_ne_zero.mpr (fun e => hn (D.inj e))
  have he : t = D.u z - D.u x := by
    unfold t
    rw [sub_eq_sub_iff_add_eq_add]
    exact hd
  have hx : meets D.u t x := ⟨z,by unfold t; abel⟩
  have hz : meets D.u t z := ⟨x,by rw [he]; abel⟩
  have hb : meets D.u t (bar x) := ⟨bar z,by rw [he,D.reflect,D.reflect]; abel⟩
  apply h
  rcases D.bound t ht x z (bar x) hx hz hb hn with hbx|hbz
  · have h' := D.reflect x
    rw [hbx,eq_sub_iff_add_eq] at h'
    simp [plus,h']
  · have h' := D.reflect x
    rw [hbz] at h'
    conv_rhs => rw [e]
    unfold plus
    rw [h']
    abel

theorem unique (x y z w : C) (h : D.plus x y ≠ -D.plus x y)
    (e : D.plus x y = D.plus z w) : (x=z ∧ y=w) ∨ (x=w ∧ y=z) := by
  by_cases hx : x=z
  · subst z
    exact .inl ⟨rfl,D.inj (add_left_cancel (sub_left_inj.mp e))⟩
  by_cases hy : x=w
  · subst w
    rw [D.swap z] at e
    exact .inr ⟨rfl,D.inj (add_left_cancel (sub_left_inj.mp e))⟩
  have hg : D.plus x y ≠ 0 := by intro hf; simp [hf] at h
  have he := D.separated e hx hy hg
  subst w
  have hz : z ≠ y := by
    intro ht
    subst y
    exact hx (D.inj (add_right_cancel (sub_left_inj.mp e)))
  have he' := D.separated e.symm (Ne.symm hx) hz (e ▸ hg)
  subst y
  exact (hx (D.diagonal h e)).elim

def sums : SumMap C A where
  add := D.plus
  bar := bar
  invol x := D.inj (by rw [D.reflect,D.reflect]; abel)
  comm := D.swap
  zero x y := by
    rw [plus,sub_eq_zero,add_comm,← eq_sub_iff_add_eq,← D.reflect]
    exact D.inj.eq_iff
  onto g hg := by
    obtain ⟨x,y,h⟩ := D.meets_all g hg
    exact ⟨x,bar y,by rw [plus,h,D.reflect]; abel⟩
  unique := D.unique

#print axioms sums
end Divisor
end CDHDLog.HyperII.Theta
