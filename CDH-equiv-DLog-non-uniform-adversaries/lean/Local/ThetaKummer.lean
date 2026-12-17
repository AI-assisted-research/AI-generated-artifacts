import ThetaReduced

/-! The alternating Kummer kernel on the reduced points. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

def K (x y : Plane) := D.th (x+y) * D.th (x-y)

@[simp] theorem k_self (x : Plane) : D.K x x = 0 := by simp [K]
@[simp] theorem k_zero (x : Plane) : D.K x 0 = D.th x ^ 2 := by simp [K,sq]
@[simp] theorem k_zero' (x : Plane) : D.K 0 x = -(D.th x ^ 2) := by simp [K,sq]
theorem k_swap (x y : Plane) : D.K x y = -D.K y x := by
  rw [K,K,add_comm x,← neg_sub y x,D.th_neg]; ring
@[simp] theorem k_neg' (x y : Plane) : D.K x (-y) = D.K x y := by
  rw [K,K,sub_neg_eq_add,← sub_eq_add_neg,mul_comm]
@[simp] theorem k_neg (x y : Plane) : D.K (-x) y = D.K x y := by
  rw [D.k_swap,D.k_neg',D.k_swap y,neg_neg]

theorem k_period (x y : Plane) (l : Lat) :
    D.K (x+lat c l) y = chi v c x (lat c l)^2 * D.K x y := by
  rw [K,K,add_right_comm,add_sub_right_comm,D.th_period,D.th_period,chi_add,chi_sub]
  field_simp
  rw [sg_sq]; ring

theorem k_period' (x y : Plane) (l : Lat) :
    D.K x (y+lat c l) = chi v c y (lat c l)^2 * D.K x y := by
  rw [D.k_swap,D.k_period,D.k_swap y]; ring

theorem k_mul (x y z : Plane) :
    D.K (x+y) z * D.K (x-y) z = D.K (x+z) y * D.K (x-z) y := by
  unfold K
  rw [add_right_comm x y z,add_sub_right_comm x y z,sub_add_eq_add_sub x y z,sub_right_comm x y z]
  exact mul_mul_mul_comm ..

theorem k_half (x y : Plane) (l : Lat) :
    D.K (x+mid c l) (y+mid c l) = chi v c (x+y) (lat c l) * sg v a l * D.K x y := by
  rw [K,K,add_add_add_comm,mid_plus,add_sub_add_right_eq_sub,D.th_period,mul_assoc]

theorem g_sq (x : Plane) (l : Lat) :
    D.K x (mid c l) = sg v a l * D.g (mid c l) x ^ 2 := by
  have he : x-mid c l = x+mid c l + lat c (-l) := by
    rw [map_neg,← mid_plus]; abel
  have h : chi v c (mid c l) (lat c l) = 1 := by rw [← mid_plus,chi_add',chi_self,one_mul]
  rw [K,g,he,D.th_period,map_neg,sg_neg,chi_neg',chi_add,h,mul_one,
    chi_swap v c x (lat c l),inv_inv,← mid_plus,chi_add]
  ring

theorem k_node_ne (x : Plane) (u : T2) : D.K x (node c u) ≠ 0 ↔ D.th (x+node c u) ≠ 0 := by
  simp [node,D.g_sq,g]

theorem k_some (x : Plane) : ∃ t, D.K x (node c t) ≠ 0 := by
  obtain ⟨t,ht⟩ := D.some_shift x
  exact ⟨t,(D.k_node_ne _ _).mpr ht⟩

theorem k_ne (x : Plane) : D.K x ≠ 0 := by
  obtain ⟨t,ht⟩ := D.k_some x
  exact fun h => ht (congrFun h _)

theorem rel_th {x y : Plane} (h : Rel c x y) : D.th x ≠ 0 ↔ D.th y ≠ 0 := by
  obtain ⟨l,rfl⟩ := h
  simp [D.th_period]

theorem rel_k {x y : Plane} (h : Rel c x y) (z : Plane) : D.K x z ≠ 0 ↔ D.K y z ≠ 0 := by
  obtain ⟨l,rfl⟩ := h
  simp [D.k_period]

theorem k_nodes (u w : T2) : D.K (node c u) (node c w) ≠ 0 ↔ color (u+w) = 1 :=
  (D.k_node_ne _ _).trans ((D.rel_th (node_sum c _ _)).trans (D.th_node _))

theorem k_f : ∃ u : Res v, u ≠ 0 ∧ ∀ x y, D.K (frob c x) (frob c y) = u * D.K x y ^ p := by
  obtain ⟨u,hu,h⟩ := D.th_f
  exact ⟨u^2,pow_ne_zero _ hu,fun x y => by
    rw [K,K,← map_add,← map_sub,h,h,mul_pow]; ring⟩

#print axioms k_mul
#print axioms k_nodes

end Normalized
end CDHDLog.HyperII.Series
