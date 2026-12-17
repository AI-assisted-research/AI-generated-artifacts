import ThetaAngular

/-! Initial forms and the improvement obtained by taking a p-th power.
In particular distinct p-th roots of unity have the same distance. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Finset
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation ℂ Γ} {x y : ℂ} {r : Γ}

@[simp] theorem red_one (v : Valuation ℂ Γ) : red v 1 = 1 := by simp [red,lead]

theorem red_pow (hx : v x ≤ 1) (n : ℕ) : red v (x^n) = red v x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,red_mul _ hx,ih]
    rw [map_pow]; exact pow_le_one₀ zero_le hx

theorem red_nat (v : Valuation ℂ Γ) (n : ℕ) : red v n = n := by
  simpa using red_coe (v := v) (n : v.valuationSubring)

theorem lead_neg (hx : v x ≤ r) : lead v r (-x) = -lead v r x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← lead_add (show v (-x) ≤ r by rwa [v.map_neg]) hx,neg_add_cancel,lead_zero]

theorem lead_sub (hx : v x ≤ r) (hy : v y ≤ r) :
    lead v r (x-y) = lead v r x - lead v r y := by
  rw [sub_eq_add_neg,lead_add hx (by rwa [v.map_neg]),lead_neg hy,sub_eq_add_neg]

theorem lead_close (hr : r ≠ 0) (hx : v x ≤ r) (hy : v y ≤ r) :
    lead v r x = lead v r y ↔ v (x-y) < r := by
  rw [← sub_eq_zero,← lead_sub hx hy]
  have h := (v.map_sub x y).trans (max_le hx hy)
  apply not_iff_not.mp
  rw [show (¬ lead v r (x-y) = 0) ↔ _ from lead_ne hr,not_lt]
  exact ⟨Eq.ge,h.antisymm⟩

theorem pow_unit (v : Valuation ℂ Γ) {n : ℕ} (hn : n ≠ 0) (h : x^n = 1) :
    v x = 1 := by
  apply (pow_eq_one_iff_of_nonneg zero_le hn).mp
  rw [← map_pow,h,map_one]

theorem geom_le (hx : v x ≤ 1) (hy : v y ≤ 1) (n : ℕ) :
    v (∑ i ∈ range n, x^i*y^(n-1-i)) ≤ 1 := by
  apply v.map_sum_le
  intro i _
  rw [map_mul,map_pow,map_pow]
  exact (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hx)).trans (pow_le_one₀ zero_le hy)

theorem geom_eq (hx : v x ≤ 1) (hy : v y ≤ 1) (he : red v x = red v y) (n : ℕ) :
    red v (∑ i ∈ range n, x^i*y^(n-1-i)) = n * (red v y)^(n-1) := by
  rw [← geom_sum₂_self,red,reduce_sum]
  · refine sum_congr rfl fun i _ => ?_
    have a : v (x^i) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ zero_le hx
    have b : v (y^(n-1-i)) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ zero_le hy
    exact (red_mul a b).trans (by rw [red_pow hx,red_pow hy,he])
  · intro i _
    rw [map_mul,map_pow,map_pow]
    exact (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hx)).trans (pow_le_one₀ zero_le hy)

theorem power_le (hx : v x ≤ 1) (hy : v y ≤ 1) (n : ℕ) :
    v (x^n-y^n) ≤ v (x-y) := by
  rw [← geom_sum₂_mul,map_mul]
  exact mul_le_of_le_one_left zero_le (geom_le hx hy _)

variable {p : ℕ} [hp : Fact p.Prime] (hs : v p < 1)
include hs

theorem power_improves (hr : 0 < r) (h : r < 1) (hx : v x ≤ 1) (hy : v y ≤ 1)
    (he : v (x-y) ≤ r) : v (x^p-y^p) < r := by
  let := char_res v hs
  have hh := (lead_close one_ne_zero hx hy).mpr (he.trans_lt h)
  have hl := geom_le hx hy p
  have ht := (lead_close one_ne_zero hl (by simp : v 0 ≤ 1)).mp (by
    exact (geom_eq hx hy hh p).trans (by rw [CharP.cast_eq_zero _ p,zero_mul,lead_zero]))
  rw [sub_zero] at ht
  rw [← geom_sum₂_mul,map_mul]
  exact (mul_le_mul_right he _).trans_lt (mul_lt_of_lt_one_left hr ht)

theorem p_root_small (h : x^p = 1) : v (x-1) < 1 := by
  let := char_res v hs
  have hx := (pow_unit v hp.out.ne_zero h).le
  apply (lead_close one_ne_zero hx (v.map_one.le)).mp
  apply sub_eq_zero.mp
  apply (pow_eq_zero_iff hp.out.ne_zero).mp
  rw [sub_pow_char,← red_pow hx,h]
  simp

omit hs in
theorem root_dist {ζ : ℂ} (hz : ζ^p = 1) (hz' : ζ ≠ 1)
    (hx : x^p = 1) : v (x-1) ≤ v (ζ-1) := by
  have hζ : IsPrimitiveRoot ζ p := orderOf_eq_prime hz hz' ▸ IsPrimitiveRoot.orderOf ζ
  obtain ⟨i,_,rfl⟩ := hζ.eq_pow_of_pow_eq_one hx
  simpa using power_le (pow_unit v hp.out.ne_zero hz).le v.map_one.le i

#print axioms power_improves
end CDHDLog.HyperII.Series
