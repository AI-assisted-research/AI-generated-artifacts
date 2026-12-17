import FrobeniusIndex

/-! Rational symmetric pairs on a theta divisor. Ordered rational pairs
and ordered Frobenius-conjugate pairs are counted together. The diagonal
has one representative of each kind. -/
noncomputable section
namespace CDHDLog.HyperII.Theta
open scoped Classical
variable {C A : Type} [AddCommGroup A]

abbrev Fix (s : C → C) := {x : C // s x = x}

def qualifies (s : C → C) (x y : C) : Bool → Prop
  | false => s x = x ∧ s y = y
  | true => s x = y ∧ s y = x

abbrev Pair (s : C → C) := {q : C × C × Bool // qualifies s q.1 q.2.1 q.2.2}

def partition (s : C → C) : Pair s ≃ (Fix s × Fix s) ⊕ Fix (s ∘ s) where
  toFun
  | ⟨(x,y,false),h⟩ => .inl (⟨x,h.1⟩,⟨y,h.2⟩)
  | ⟨(x,y,true),h⟩ => .inr ⟨x,by change s (s x) = x; rw [h.1,h.2]⟩
  invFun
  | .inl (x,y) => ⟨(x.val,y.val,false),x.property,y.property⟩
  | .inr x => ⟨(x.val,s x.val,true),rfl,x.property⟩
  left_inv := by
    rintro ⟨⟨x,y,b⟩,h⟩
    cases b
    · rfl
    · exact Subtype.ext (Prod.ext rfl (Prod.ext h.1 rfl))
  right_inv := by rintro (⟨x,y⟩|x) <;> rfl

/-- The sum map on geometric points, centered at the class of a
hyperelliptic fiber. No finiteness of the ambient group is needed. -/
structure SumMap (C A : Type) [AddCommGroup A] where
  add : C → C → A
  bar : C → C
  invol : Function.Involutive bar
  comm : ∀ x y, add x y = add y x
  zero : ∀ x y, add x y = 0 ↔ y = bar x
  onto : ∀ g : A, g ≠ 0 → ∃ x y, add x y = g
  unique : ∀ x y z w, add x y ≠ -add x y → add x y = add z w →
    (x=z ∧ y=w) ∨ (x=w ∧ y=z)

namespace SumMap
variable (D : SumMap C A) (s : C → C)
abbrev Fiber (g : A) := {q : Pair s // D.add q.val.1 q.val.2.1 = g}

def zeroFiber (hc : Function.Commute s D.bar) :
    D.Fiber s 0 ≃ Fix s ⊕ Fix (D.bar ∘ s) where
  toFun
  | ⟨⟨(x,y,false),h⟩,_⟩ => .inl ⟨x,h.1⟩
  | ⟨⟨(x,y,true),h⟩,e⟩ => .inr ⟨x,by
      have h' := (D.zero x y).mp e
      change D.bar (s x) = x
      rw [h.1,h',D.invol x]⟩
  invFun
  | .inl ⟨x,h⟩ => ⟨⟨(x,D.bar x,false),h,by rw [hc x,h]⟩,(D.zero ..).mpr rfl⟩
  | .inr ⟨x,h⟩ => ⟨⟨(x,D.bar x,true),
      (D.invol.injective (h.trans (D.invol x).symm)),(hc x).trans h⟩,(D.zero ..).mpr rfl⟩
  left_inv := by
    rintro ⟨⟨⟨x,y,b⟩,h⟩,e⟩
    have h' := (D.zero x y).mp e
    subst y
    cases b <;> rfl
  right_inv := by rintro (x|x) <;> rfl

theorem fiber_two {g : A} (hg : g ≠ -g) (x y : C) (e : D.add x y = g)
    (h : (s x=x ∧ s y=y) ∨ (s x=y ∧ s y=x)) :
    Nat.card (D.Fiber s g) = 2 := by
  have two (i j : Bool) (hi : qualifies s x y i) (hj : qualifies s y x j)
      (hd : (x,y,i) ≠ (y,x,j))
      (hs : ∀ z w b, qualifies s z w b → ((z=x ∧ w=y) ∨ (z=y ∧ w=x)) →
        (z,w,b) = (x,y,i) ∨ (z,w,b) = (y,x,j)) : Nat.card (D.Fiber s g) = 2 := by
    apply Nat.card_eq_two_iff.mpr
    refine ⟨⟨⟨(x,y,i),hi⟩,e⟩,⟨⟨(y,x,j),hj⟩,(D.comm y x).trans e⟩,?_,?_⟩
    · exact fun he => hd (congrArg (fun q : D.Fiber s g => q.val.val) he)
    · apply Set.eq_univ_of_forall
      rintro ⟨⟨⟨z,w,b⟩,hq⟩,he⟩
      have hu := D.unique z w x y (by rw [he]; exact hg) (he.trans e.symm)
      rcases hs z w b hq hu with hr|hr
      · exact Set.mem_insert_iff.mpr (Or.inl (Subtype.ext (Subtype.ext hr)))
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr (Subtype.ext (Subtype.ext hr)))
  by_cases hxy : x = y
  · subst y
    have h₀ : s x = x := h.elim And.left And.left
    refine two false true ⟨h₀,h₀⟩ ⟨h₀,h₀⟩ (by simp) ?_
    rintro z w b _ (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> cases b <;> simp
  rcases h with h|h
  · refine two false false h ⟨h.2,h.1⟩ (by simp [hxy]) ?_
    intro z w b hb hw
    rcases hw with ⟨hz,hw⟩|⟨hz,hw⟩ <;> subst z <;> subst w <;> cases b
    · exact Or.inl rfl
    · exact (hxy (h.1.symm.trans hb.1)).elim
    · exact Or.inr rfl
    · exact (hxy (h.1.symm.trans hb.2)).elim
  · refine two true true h ⟨h.2,h.1⟩ (by simp [hxy]) ?_
    intro z w b hb hw
    rcases hw with ⟨hz,hw⟩|⟨hz,hw⟩ <;> subst z <;> subst w <;> cases b
    · exact (hxy (hb.1.symm.trans h.1)).elim
    · exact Or.inl rfl
    · exact (hxy (hb.2.symm.trans h.1)).elim
    · exact Or.inr rfl

#print axioms fiber_two
end SumMap
end CDHDLog.HyperII.Theta
