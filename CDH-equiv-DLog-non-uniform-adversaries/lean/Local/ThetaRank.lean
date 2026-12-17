import ThetaKummer
import ThetaMeet

/-! Passing linear dependence and intersections of level-two sections through reduction. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

def complexK (y x : Plane) := D.f (y+x) * D.f (y-x)

theorem complexK_level (y : Plane) : Level c 2 (D.complexK y) := by
  have he := (D.seed.level.product D.seed.level 1 y (-y) (by simp)).smul (-1)
  convert he using 1
  funext x
  rw [complexK,add_comm y x,← neg_sub x y,D.seed.odd]
  simp [sub_eq_add_neg]

theorem complexK_le (y x : Plane) : v (D.complexK y x) ≤ D.M y^2 * D.M x^2 := by
  rw [complexK,← D.law,map_mul]
  exact mul_le_mul (D.le _) (D.le _) zero_le zero_le

theorem k_lead (y x : Plane) :
    lead v (D.M y^2 * D.M x^2) (D.complexK y x) = D.K y x := by
  rw [complexK,← D.law,lead_mul (D.le _) (D.le _)]; rfl

theorem combo_lead {ι : Type} [Fintype ι] (y : ι → Plane) (d : ι → ℂ) {r : Γ}
    (h : ∀ i, v (d i)*D.M (y i)^2 ≤ r) (x : Plane) :
    lead v (r * D.M x^2) (∑ i, d i * D.complexK (y i) x) =
    ∑ i, lead v (r / D.M (y i)^2) (d i) * D.K (y i) x := by
  have he (i : ι) : v (d i * D.complexK (y i) x) ≤ r * D.M x^2 := by
    rw [map_mul]
    apply (mul_le_mul_right (D.complexK_le _ _) _).trans
    rw [← mul_assoc]; exact mul_le_mul_left (h i) _
  rw [reduce_sum (fun i _ => he i)]
  apply Finset.sum_congr rfl
  intro i _
  have hh := D.nonzero (y i)
  have ht := (le_div_iff₀ (pow_pos (D.pos (y i)) 2)).mpr (h i)
  rw [← D.k_lead,← lead_mul ht (D.complexK_le _ _),← mul_assoc,
    div_mul_cancel₀ _ (pow_ne_zero _ hh)]

#print axioms complexK_level

theorem k_depend {ι : Type} [Fintype ι] (y : ι → Plane) (hι : 4 < Fintype.card ι) :
    ∃ d : ι → Res v, (∀ x, ∑ i, d i * D.K (y i) x = 0) ∧ ∃ i, d i ≠ 0 := by
  let V (i : ι) : sections c 2 := ⟨_,D.complexK_level (y i)⟩
  have hn : ¬ LinearIndependent ℂ V := fun hi =>
    (not_lt.mpr (hi.fintype_card_le_finrank.trans (dim_sections c 2))) hι
  obtain ⟨d,hd,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hn
  have h (x : Plane) : ∑ j, d j * D.complexK (y j) x = 0 := by
    have hh := congrArg (fun w : sections c 2 => w.val x) hd
    simpa [V] using hh
  let r (j : ι) := v (d j) * D.M (y j)^2
  obtain ⟨k,_,hk⟩ := Finset.univ.exists_max_image r ⟨i,Finset.mem_univ _⟩
  have hp : 0 < r k := (mul_pos (v.pos_iff.mpr hi) (pow_pos (D.pos (y i)) 2)).trans_le
    (hk i (Finset.mem_univ _))
  refine ⟨_,fun x => (D.combo_lead y d (r := r k) (fun j => hk j (Finset.mem_univ _)) x).symm.trans
    (by rw [h,lead_zero]),k,?_⟩
  exact (lead_ne (div_pos hp (pow_pos (D.pos (y k)) 2)).ne').mpr
    ((eq_div_iff (pow_ne_zero _ (D.nonzero _))).mpr rfl)

theorem lift_coeff (t : Plane) (u : Res v) :
    ∃ w : ℂ, v w * D.M t^2 ≤ 1 ∧ lead v (1 / D.M t^2) w = u := by
  obtain ⟨i,hi⟩ := height_eq v c D.f t
  let b := move c 1 (node c i) D.f t
  have hb : v b = D.M t := hi.symm
  have hn : b ≠ 0 := v.ne_zero_iff.mp (by rw [hb]; exact D.nonzero t)
  obtain ⟨w,hw,he⟩ := red_lift (v:=v) (u * ac v (b^2))
  refine ⟨w/b^2,?_,?_⟩
  · rw [v.map_div,map_pow,hb,div_mul_cancel₀ _ (pow_ne_zero _ (D.nonzero _))]
    exact hw
  · have hh := lead_scale (b^2) (x:=w/b^2) (r:=1/D.M t^2) (v:=v)
      (by rw [v.map_div,map_pow,hb]; exact div_le_div_of_nonneg_right hw zero_le)
    rw [map_pow,hb,mul_one_div_cancel (pow_ne_zero _ (D.nonzero t)),
      mul_div_cancel₀ _ (pow_ne_zero _ hn)] at hh
    apply mul_left_cancel₀ (show ac v (b^2) ≠ 0 by simp [hn])
    rw [← hh]
    exact he.trans (mul_comm _ _)

theorem cut {ι : Type} [Fintype ι] (y : ι → Plane) (d : ι → Res v) :
    ∃ z, D.th z = 0 ∧ ∑ i, d i * D.K (y i) z = 0 := by
  choose w hw he using fun i => D.lift_coeff (y i) (d i)
  have hg := Level.sum (s := Finset.univ) (g := fun i z => w i * D.complexK (y i) z)
    (fun i _ => (D.complexK_level (y i)).smul _)
  have hf : Level c 2 (fun z => D.f z ^ 2) := D.seed.level.pow 2
  obtain ⟨z,hz,h⟩ := hf.meet (by decide) hg
  refine ⟨z,D.th_zero_of (by simpa using hz),?_⟩
  have hh := D.combo_lead y w hw z
  simp only [he,h,lead_zero] at hh
  exact hh.symm

theorem meet (t : Plane) : ∃ z, D.th z = 0 ∧ D.th (z+t) = 0 := by
  obtain ⟨z,hz,ht⟩ := D.seed.level.meet_translate (by decide) D.seed.level t
  exact ⟨z,D.th_zero_of hz,D.th_zero_of ht⟩

#print axioms k_depend
#print axioms cut

end Normalized
end CDHDLog.HyperII.Series
