import ThetaResidue

/-! Initial forms of the same weight can be added. In particular all
homogeneous theta identities with unit coefficients survive reduction. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open IsLocalRing
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation ℂ Γ)

abbrev Res := ResidueField v.valuationSubring

theorem char_res {p : ℕ} [hp : Fact p.Prime] (hs : v p < 1) :
    CharP (Res v) p := by
  apply (CharP.charP_iff_prime_eq_zero hp.out).mpr
  rw [← map_natCast (residue v.valuationSubring),residue_eq_zero_iff,
    Valuation.mem_maximalIdeal_iff]
  simpa using hs

def ac : ℂ →*₀ Res v := (angular_exists v.valuationSubring).choose

def lead (r : Γ) (x : ℂ) : Res v := if v x = r then ac v x else 0
abbrev red := lead v 1

variable {v} {x y : ℂ} {r s : Γ}

theorem lead_self (x : ℂ) : lead v (v x) x = ac v x := by simp [lead]
theorem lead_small (h : v x < r) : lead v r x = 0 := ite_eq_right h.ne
theorem lead_eq (h : v x = r) : lead v r x = ac v x := ite_eq_left h

@[simp] theorem lead_zero (v : Valuation ℂ Γ) (r : Γ) : lead v r 0 = 0 := by simp [lead]

theorem lead_ne (h : r ≠ 0) : lead v r x ≠ 0 ↔ v x = r := by
  by_cases e : v x = r
  · have hn := v.ne_zero_iff.mp (e.symm ▸ h)
    simp [lead,e,hn]
  simp [lead,e]

theorem red_coe (x : v.valuationSubring) : red v x = residue _ x := by
  have he := v.mem_valuationSubring_iff x |>.mp x.property
  rcases he.eq_or_lt with he|he
  · have hu : IsUnit x := by
      apply (residue_ne_zero_iff_isUnit x).mp
      rw [Ne,residue_eq_zero_iff,Valuation.mem_maximalIdeal_iff,he]
      exact lt_irrefl _
    exact (lead_eq he).trans ((angular_exists v.valuationSubring).choose_spec x hu)
  · rw [red,lead_small he,eq_comm,residue_eq_zero_iff,Valuation.mem_maximalIdeal_iff]
    exact he

theorem red_lift (w : Res v) : ∃ z, v z ≤ 1 ∧ red v z = w := by
  obtain ⟨z,rfl⟩ := residue_surjective w
  exact ⟨z,(v.mem_valuationSubring_iff _).mp z.property,red_coe z⟩

theorem red_add (hx : v x ≤ 1) (hy : v y ≤ 1) :
    red v (x+y) = red v x + red v y := by
  let a : v.valuationSubring := ⟨x,(v.mem_valuationSubring_iff _).mpr hx⟩
  let b : v.valuationSubring := ⟨y,(v.mem_valuationSubring_iff _).mpr hy⟩
  change red v ↑(a+b) = red v ↑a + red v ↑b
  rw [red_coe,red_coe,red_coe,map_add]

theorem lead_mul (hx : v x ≤ r) (hy : v y ≤ s) :
    lead v (r*s) (x*y) = lead v r x * lead v s y := by
  rcases eq_or_ne x 0 with rfl|hx'
  · simp
  rcases eq_or_ne y 0 with rfl|hy'
  · simp
  rcases hx.eq_or_lt with h|h
  · rcases hy.eq_or_lt with k|k
    · simp [lead,h,k]
    rw [lead_small k,mul_zero]
    apply lead_small
    rw [map_mul,← h]
    exact mul_lt_mul_of_pos_left k (v.pos_iff.mpr hx')
  · rw [lead_small h,zero_mul]
    apply lead_small
    rw [map_mul]
    exact (mul_lt_mul_of_pos_right h (v.pos_iff.mpr hy')).trans_le (by gcongr)

theorem red_mul (hx : v x ≤ 1) (hy : v y ≤ 1) :
    red v (x*y) = red v x * red v y := by simpa [red] using lead_mul hx hy

theorem lead_add (hx : v x ≤ r) (hy : v y ≤ r) :
    lead v r (x+y) = lead v r x + lead v r y := by
  rcases eq_or_ne r 0 with rfl|hr
  · have ha := v.zero_iff.mp (nonpos_iff_eq_zero.mp hx)
    have hb := v.zero_iff.mp (nonpos_iff_eq_zero.mp hy)
    simp [ha,hb]
  by_cases ha : ∃ a : ℂ, v a = r
  · obtain ⟨a,rfl⟩ := ha
    have h (z : ℂ) (hz : v z ≤ v a) : v (z/a) ≤ 1 := by
      rw [v.map_div]; exact (div_le_one₀ (pos_of_ne_zero hr)).mpr hz
    have hh (z : ℂ) (hz : v z ≤ v a) :
        lead v (v a) z = red v (z/a) * ac v a := by
      simpa only [one_mul,div_mul_cancel₀ _ (v.ne_zero_iff.mp hr),lead_self] using
        lead_mul (h z hz) (le_refl (v a))
    rw [hh _ ((v.map_add _ _).trans (max_le hx hy)),hh _ hx,hh _ hy,
      add_div,red_add (h _ hx) (h _ hy),add_mul]
  · simp only [not_exists] at ha
    simp [lead,ha]

theorem reduce_sum {ι : Type} {S : Finset ι} {f : ι → ℂ}
    (h : ∀ i ∈ S, v (f i) ≤ r) :
    lead v r (∑ i ∈ S, f i) = ∑ i ∈ S, lead v r (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi,Finset.sum_insert hi,lead_add h.1 (v.map_sum_le h.2),ih h.2]

#print axioms lead_add
end CDHDLog.HyperII.Series
