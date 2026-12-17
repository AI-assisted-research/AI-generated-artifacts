import ThetaHeight

/-! A balanced choice of four half-periods remains a tuple of half-periods
under the Hadamard involution. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

variable {p : ℕ} [Fact p.Prime] {a b : ℤ} (c : CMRoots p a b)

def nodes (u v t r : T2) := quad (node c u) (node c v) (node c t) (node c r)

def halves (X : Quad) := Killed c 2 X.1.1 ∧ Killed c 2 X.1.2 ∧
  Killed c 2 X.2.1 ∧ Killed c 2 X.2.2

theorem node_quad (u v t r : T2) :
    Rel c (node c u+node c v+node c t+node c r) (node c (u+v+t+r)) :=
  ((((node_sum c u v).add (Rel.refl c _)).trans (node_sum c _ t)).add
    (Rel.refl c _)).trans (node_sum c _ r)

theorem half_rel {x : Plane} (h : Rel c x 0) : Killed c 2 (half x) := by
  obtain ⟨l,hl⟩ := h
  exact ⟨l,by rw [double_half,hl,zero_add]⟩

theorem neg_node_rel (u : T2) : Rel c (-node c u) (node c u) := by
  refine ⟨-lift2 u,?_⟩
  rw [map_neg,← double_mid,two_smul,node]; abel

theorem balance {u v t r : T2} (he : u+v+t+r = 0) :
    halves c (turn (nodes c u v t r)) := by
  have H := node_quad c u v t r
  rw [he,node_zero] at H
  have h (x y z : Plane) (hx : Rel c x (node c v)) (hy : Rel c y (node c t))
      (hz : Rel c z (node c r)) : Killed c 2 (half (node c u + x + y + z)) :=
    half_rel c (((((Rel.refl c _).add hx).add hy).add hz).trans H)
  unfold nodes
  rw [turn_quad,sub_eq_add_neg,sub_eq_add_neg,sub_eq_add_neg,sub_eq_add_neg,sub_eq_add_neg]
  exact ⟨half_rel c H,h _ _ _ (Rel.refl c _) (neg_node_rel c _) (neg_node_rel c _),
    h _ _ _ (neg_node_rel c _) (Rel.refl c _) (neg_node_rel c _),
    h _ _ _ (neg_node_rel c _) (neg_node_rel c _) (Rel.refl c _)⟩

def quadForm (T X : Quad) := form c T.1.1 X.1.1 + form c T.1.2 X.1.2 +
  form c T.2.1 X.2.1 + form c T.2.2 X.2.2

theorem turn_isometry (T X : Quad) :
    quadForm c (turn T) (turn X) = quadForm c T X := by
  simp only [quadForm,turn,quad,form_half,form_half',form_add,form_add',form_sub,form_sub']
  ring

theorem diag_form (X : Quad) (t : Plane) :
    quadForm c (diag t) (turn X) = form c (t+t) X.1.1 := by
  change form c t _ + form c t _ + form c t _ + form c t _ = _
  rw [← form_add',← form_add',← form_add']
  change form c t (total (turn X)) = _
  rw [turn_total,form_add,form_add']

theorem diag_translate (T X : Quad) (l : Lat) :
    quadForm c (turn T + diag (mid c l)) (turn X) =
    quadForm c T X + form c (lat c l) X.1.1 := by
  have h (A B Y : Quad) : quadForm c (A+B) Y = quadForm c A Y + quadForm c B Y := by
    simp [quadForm]; ring
  rw [h,turn_isometry,diag_form,mid_plus]

#print axioms turn_isometry
end CDHDLog.HyperII.Series
