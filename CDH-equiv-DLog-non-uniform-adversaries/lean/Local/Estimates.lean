import Quadratic

/-! The three sign counts imply the numerical hypotheses for §4.2. -/
noncomputable section
namespace CDHDLog.Character
open Finset Filter
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {f : Pol p}

def failedShift (h : (ZMod p)ˣ) :=
  univ.filter (fun u : (ZMod p)ˣ =>
    ∀ j : Fin (ell p), IsSquare (((h/u^10 : (ZMod p)ˣ) : ZMod p) + (j.val : ZMod p)))

/-- The excluded zero offsets cost at most ℓ additional values before
pulling the exceptional set back along the tenth-power scaling. -/
theorem failedShift_bound (h : (ZMod p)ˣ) :
    (failedShift h).card ≤ ((positives p).card + ell p) * 10 := by
  let V := (failedShift h).image (fun u => h / u^10)
  let Z := (univ : Finset (Fin (ell p))).image (fun j => -(j.val : ZMod p))
  have hz : Z.card ≤ ell p := card_image_le.trans (by simp)
  have he : V.image (Units.val : (ZMod p)ˣ → ZMod p) ⊆ positives p ∪ Z := by
    intro z hmem
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hmem
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hw
    by_cases hZ : ((h / u^10 : (ZMod p)ˣ) : ZMod p) ∈ Z
    · exact mem_union_right _ hZ
    refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩)
    apply chi_square _ ((mem_filter.mp hu).2 j)
    exact fun e => hZ (mem_image.mpr ⟨j,mem_univ _,(eq_neg_of_add_eq_zero_left e).symm⟩)
  have hc : V.card ≤ (positives p).card + ell p := by
    rw [← card_image_of_injective V Units.val_injective]
    exact (card_le_card he).trans ((card_union_le _ _).trans (Nat.add_le_add_left hz _))
  exact (scaling_card h (failedShift h)).trans (Nat.mul_le_mul_right _ hc)

theorem prelim_lower (h : (ZMod p)ˣ) :
    (rootsAbove f).card ≤ (prelim f h).card + ((positives p).card + ell p) * 10 + 1 := by
  let V := prelim f h ∪ failedShift h
  have he : rootsAbove f ⊆ insert 0 (V.image (Units.val : (ZMod p)ˣ → ZMod p)) := by
    intro z hz
    by_cases h₀ : z = 0
    · exact mem_insert.mpr (Or.inl h₀)
    let u := Units.mk0 z h₀
    refine mem_insert.mpr (Or.inr (mem_image.mpr ⟨u,?_,rfl⟩))
    by_cases hu : u ∈ failedShift h
    · exact mem_union_right _ hu
    simp only [failedShift, mem_filter, mem_univ, true_and] at hu
    push Not at hu
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2, hu⟩)
  have hc := (card_le_card he).trans (card_insert_le _ _)
  exact hc.trans (Nat.add_le_add_right
    (card_image_le.trans ((card_union_le _ _).trans (Nat.add_le_add_left (failedShift_bound h) _))) _)

theorem large_sqrt (hp : 100 * (1000 * ell p^2)^2 < p) :
    10000 * (ell p : ℝ) ≤ Real.sqrt p := by
  have hl : 1 ≤ ell p := Nat.clog_pos (by decide) (Fact.out : p.Prime).one_lt
  have hn : (10000 * ell p)^2 ≤ p := by
    have hc : ell p ≤ ell p ^ 2 := by nlinarith
    calc
      _ ≤ (10000 * ell p ^ 2)^2 := by gcongr
      _ = 100 * (1000 * ell p^2)^2 := by ring
      _ ≤ p := hp.le
  exact (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast hn)

theorem prelim_enough (h : (ZMod p)ˣ) (hl : (1:ℝ) ≤ ell p)
    (hp : 10000 * (ell p : ℝ) ≤ Real.sqrt p)
    (hpos : ((positives p).card : ℝ) ≤ 3 * ell p * Real.sqrt p)
    (hroots : (p : ℝ) - 30 * Real.sqrt p ≤ 2 * (rootsAbove f).card) :
    2 * p ≤ 5 * (prelim f h).card := by
  have hb : ((rootsAbove f).card : ℝ) ≤
      (prelim f h).card + ((positives p).card + ell p) * 10 + 1 := by
    exact_mod_cast prelim_lower (f := f) h
  have hs : (1:ℝ) ≤ Real.sqrt p := by linarith
  have h₁ := mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg (p:ℝ))
  have h₂ := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) (ell p))
  have h₃ := mul_le_mul_of_nonneg_right hp (Real.sqrt_nonneg (p:ℝ))
  rw [← sq, Real.sq_sqrt (by positivity)] at h₃
  have he : 2 * (p:ℝ) ≤ 5 * (prelim f h).card := by linarith
  exact_mod_cast he

theorem of_weil (hw : Weil) : CharacterEstimates := by
  intro b _
  filter_upwards [large_cutoff, eventually_gt_atTop 2] with p hlarge hp
  intro inst a J hg
  let f := quintic a
  let h := Units.mk0 (f.eval 0) (hg.2.1 0)
  have hn : 1 ≤ ell p := Nat.clog_pos (by decide) inst.out.one_lt
  have hl : 25 * ell p < p := by
    have : ell p ≤ ell p ^ 2 := by nlinarith
    nlinarith
  obtain ⟨c,hc⟩ := greedy_exists (quintic_degree a) (hg.2.1 0) hl
  have hS := large_sqrt hlarge
  have hL : (1 : ℝ) ≤ ell p := by exact_mod_cast hn
  have hratio : (p : ℝ) / 2^ell p ≤ 1 := by
    rw [div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) p
  have hprod : (2:ℝ) ≤ ell p * Real.sqrt p := by nlinarith
  refine ⟨h,c,rfl,hc,?_,?_⟩
  · linarith [misses_bound hw hp.ne' hg.1 (quintic_degree a) hc]
  · apply prelim_enough h hL hS
    · linarith [positives_bound hw hp.ne' (by omega)]
    · linarith [roots_bound hw hp.ne' hg.1 (quintic_degree a) hg.2.1, Real.sqrt_nonneg (p:ℝ)]

#print axioms of_weil
end CDHDLog.Character
