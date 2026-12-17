import ThetaNullSigns

/-! The two-torsion consists of the nodes, with only the origin fixed. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

theorem null_of_cut {x y z : Plane} (hx : D.Cut x) (hy : D.Cut y)
    (hxy : D.K x y ≠ 0) (hz : D.Cut z) (hu : D.K z x = 0) (hv : D.K z y = 0) :
    z ∈ D.null := by
  obtain ⟨a,b,d,h⟩ := D.plane_span hx hy hxy hz
  have hd : d = 0 := by
    rw [h,D.cut_k hx,D.k_self,D.k_swap y] at hu
    simpa [hxy] using hu
  have hb : b = 0 := by
    rw [h,D.cut_k hy,D.k_self] at hv
    simpa [hxy] using hv
  have he (t : Plane) : D.K z t = a * D.K 0 t := by simp [h,hd,hb]
  refine ⟨a,?_,he⟩
  obtain ⟨t,ht⟩ := D.k_some z
  exact left_ne_zero_of_mul (by rw [← he]; exact ht : a * D.K 0 (node c t) ≠ 0)

theorem null_of_odd {z : Plane} (h : ∀ t, color t = 0 → D.coord t z = 0) : z ∈ D.null := by
  have he (t : T2) (ht : color t = 0) : D.K z (node c t) = 0 := by rw [D.coord_sq,h t ht]; simp
  exact D.null_of_cut ((D.cut_node _).mpr (slot_color 0)) ((D.cut_node _).mpr (slot_color 1))
    ((D.k_nodes _ _).mpr (slot_pair (by decide))) (by simpa [Cut] using h 0 color_zero)
    (he _ (slot_color _)) (he _ (slot_color _))

theorem node_null (t : T2) : node c t ∈ D.null ↔ t = 0 := by
  refine ⟨fun h => ?_,fun h => by rw [h,node_zero]; exact D.null.zero_mem⟩
  by_contra ht
  obtain ⟨i,j,hij,rfl⟩ := edge_labels t ht
  obtain ⟨k,hi,hj,_⟩ := other_label i j i j
  have he := (D.mem_null.mp h).ne (node c (mark k))
  rw [D.k_nodes,add_comm,edge_incidence i j k hij] at he
  exact he.mp ⟨hi,hj⟩ (D.cut_k ((D.cut_node _).mpr (mark_color k)))

theorem two_node {x : Plane} (hx : x+x ∈ D.null) : ∃ t, x + node c t ∈ D.null := by
  obtain ⟨s,h⟩ := D.two_signs hx
  refine ⟨s,D.null_of_odd ?_⟩
  obtain ⟨u,hu,hu'⟩ := D.common_node (x+node c s) 0
  have hc : color u = 1 := by simpa using hu'
  intro t ht
  by_contra hn
  have hh := h _ _ ((D.coord_shift _ _ _).mp hn)
    ((D.coord_shift _ _ _).mp ((D.coord_ne _ _).mpr hu))
  rw [← add_assoc,← add_assoc,CharTwo.add_self_eq_zero,zero_add,zero_add,
    paritySign,paritySign,ht,hc] at hh
  simp at hh
  apply D.two_ne
  rw [show (2:Res v) = 1+1 by norm_num]
  exact eq_neg_iff_add_eq_zero.mp hh

theorem two_fixed {x : Plane} (hx : x+x ∈ D.null) (hf : frob c x - x ∈ D.null) :
    x ∈ D.null := by
  obtain ⟨t,ht⟩ := D.two_node hx
  have he := D.null.sub_mem (D.null.sub_mem (D.null_f ht) hf) ht
  rw [map_add,show frob c x + frob c (node c t) - (frob c x - x) - (x + node c t) =
    frob c (node c t) - node c t by abel] at he
  obtain ⟨l,hl⟩ := Rel.f_node (c:=c) D.seed.ord.ha D.seed.ord.hp D.seed.ord.hb t
  obtain ⟨m,hm⟩ := node_sum c (rot t) t
  have hu := D.null.add_mem (D.null.sub_mem he (D.lat_mem l)) (D.lat_mem (lift2 t))
  rw [hl,← mid_plus c (lift2 t),← show node c t = mid c (lift2 t) by rfl,
    show node c (rot t) + lat c l - node c t - lat c l + (node c t + node c t) =
      node c (rot t) + node c t by abel,hm] at hu
  have h₀ := (D.node_null (rot t+t)).mp (by simpa using D.null.sub_mem hu (D.lat_mem m))
  rw [add_eq_zero_iff_eq_neg,CharTwo.neg_eq] at h₀
  simpa [rot_fixed _ h₀] using ht

#print axioms two_fixed

end Normalized
end CDHDLog.HyperII.Series
