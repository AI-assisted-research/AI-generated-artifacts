import ThetaWalsh

/-! The fourth powers of the theta constants are eigenvectors of the finite Fourier transform. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

def fourth (t : T2) := paritySign v t * D.th (node c t)^4

theorem fourth_ne (t : T2) : D.fourth t ≠ 0 ↔ color t = 1 := by simp [fourth]

theorem diag_tile (l m : Lat) :
    tile c D.f l (diag (mid c m)) =
    sign a l * sign a m * phase (form c (lat c l) (lat c m)) * D.f (mid c l)^4 := by
  have he : form c (lat c l) (mid c m) + form c (mid c l) (lat c m) =
      form c (lat c l) (lat c m) := by
    rw [mid,mid,form_half,form_half',add_halves]
  rw [tile_def,turn_four,mid_plus,first,diag,diag,quad_add,zero_add,tensor_quad,
    add_comm (lat c m),D.seed.level.period,pow_one,← he,phase_add]
  change sign a l * phase (form c (lat c l) (mid c m)) * _ = _
  ring

theorem diag_val (u t : T2) :
    v (tile c D.f (lift2 t) (diag (node c u))) ≤ 1 := by
  rw [node,D.diag_tile,map_mul,map_mul,map_mul,val_sign,val_sign,
    (tors_lat c _).phase_unit v (tors_lat c _),map_pow,one_mul,one_mul,one_mul]
  exact pow_le_one₀ zero_le (D.seed.upper _)

theorem diag_reduce (u t : T2) : red v (tile c D.f (lift2 t) (diag (node c u))) =
    paritySign v u * (eta v u t * D.fourth t) := by
  let L := lift2 t
  let M := lift2 u
  let r := sign a L * sign a M * phase (form c (lat c L) (lat c M))
  have hr : v r = 1 := by
    simp only [r,map_mul,val_sign,(tors_lat c _).phase_unit v (tors_lat c _),one_mul]
  have hs : ac v r = paritySign v t * paritySign v u * eta v u t := by
    change ac v (_ * _ * _) = _
    rw [map_mul,map_mul]
    change sg v a L * sg v a M * chi v c (lat c L) (lat c M) = _
    rw [parity_sign v D.seed.ord.ha,parity_sign v D.seed.ord.ha,chi_eta v c D.seed.ord.ha,
      eta_swap]; simp [L,M]
  rw [node,D.diag_tile]
  change red v (r * D.f (node c t)^4) = _
  have hb : v (D.f (node c t)^4) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ zero_le (D.seed.upper t)
  rw [red_mul hr.le hb,red_pow (D.seed.upper t),show red v r = _ from lead_eq hr,hs,
    fourth,th,D.on_tors (tors_node c _)]
  unfold red; ring

theorem fourth_transform :
    ∃ j : Res v, j ≠ 0 ∧ ∀ u, ∑ t, eta v u t * D.fourth t = j * D.fourth u := by
  obtain ⟨j,hj,_,he⟩ := D.seed.relation
  refine ⟨ac v j,(map_ne_zero _).mpr (v.ne_zero_iff.mp (by rw [hj]; exact one_ne_zero)),fun u => ?_⟩
  have hh : red v (join c D.f (diag (node c u))) =
      paritySign v u * (∑ t, eta v u t * D.fourth t) := by
    rw [join,red,reduce_sum (fun t _ => D.diag_val u t),Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => D.diag_reduce u t
  have ht := he (diag (node c u))
  rw [diag,tensor_quad,show D.f (node c u)*D.f (node c u)*D.f (node c u)*D.f (node c u)
    = D.f (node c u)^4 by ring] at ht
  have hb : v (D.f (node c u)^4) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ zero_le (D.seed.upper u)
  rw [diag,ht,red_mul hj.le hb,show red v j = _ from lead_eq hj,red_pow (D.seed.upper u)] at hh
  apply mul_left_cancel₀ (paritySign_ne v u)
  rw [← hh,fourth,th,D.on_tors (tors_node c _),mul_left_comm (paritySign v u),← mul_assoc (paritySign v u),← sq,paritySign_sq,one_mul]

#print axioms fourth_transform

end Normalized
end CDHDLog.HyperII.Series
