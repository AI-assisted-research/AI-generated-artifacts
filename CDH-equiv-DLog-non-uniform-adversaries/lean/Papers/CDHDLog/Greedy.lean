import Recovery

/-! Greedy multipliers in §4.2, p. 6. The 25 exclusions come from
ordered pairs of geometric roots, including roots in extension fields. -/
noncomputable section
namespace CDHDLog.Character
open Finset Polynomial
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {f : Pol p}

theorem quintic_degree (a : Fin 4 → ZMod p) : (quintic a).natDegree = 5 := by
  unfold quintic
  compute_degree!

def excluded (f : Pol p) (x : ZMod p) :=
  univ.filter (fun y : ZMod p => ¬IsCoprime (f.comp (C x * X)) (f.comp (C y * X)))

theorem excluded_le (hdeg : f.natDegree = 5) (hf : f.eval 0 ≠ 0) (x : ZMod p) :
    (excluded f x).card ≤ 25 := by
  let L := AlgebraicClosure (ZMod p)
  let e := algebraMap (ZMod p) L
  let R := (f.aroots L).toFinset
  have he : Function.Injective e := (algebraMap (ZMod p) L).injective
  have hcard : R.card ≤ 5 := by
    refine le_trans (Multiset.toFinset_card_le _) ?_
    exact (card_roots' _).trans (natDegree_map_le.trans hdeg.le)
  let b := fun t : L × L => e x * t.2 / t.1
  have hsub : (excluded f x).image e ⊆ (R ×ˢ R).image b := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    have hc := (mem_filter.mp hy).2
    rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed (ZMod p) L] at hc
    push Not at hc
    obtain ⟨r,hx,hy⟩ := hc
    simp only [aeval_comp, map_mul, aeval_C, aeval_X] at hx hy
    have hn : f ≠ 0 := fun h => hf (by simp [h])
    have hn' : e x * r ≠ 0 := by
      intro h
      rw [h, aeval_def, eval₂_at_zero, coeff_zero_eq_eval_zero] at hx
      exact hf (he (hx.trans (map_zero e).symm))
    refine mem_image.mpr ⟨(e x * r, e y * r), ?_, ?_⟩
    · exact mem_product.mpr ⟨Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨hn,hx⟩),
        Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨hn,hy⟩)⟩
    · exact (div_eq_iff hn').mpr (by ring)
  rw [← card_image_of_injective (excluded f x) he]
  exact ((card_le_card hsub).trans card_image_le).trans
    (by rw [card_product]; exact Nat.mul_le_mul hcard hcard)

/-- There is an allowed residue among 1 through 25j+1. -/
theorem next_exists (hdeg : f.natDegree = 5) (hf : f.eval 0 ≠ 0)
    (c : Fin (ell p) → ZMod p) (j : Fin (ell p)) (hp : 25*j.val + 1 < p) :
    ∃ r : ZMod p, available f c j r ∧ r.val ≤ 25*j.val + 1 := by
  let B := (Iio j).biUnion fun i => excluded f (c i)
  let S := Icc 1 (25*j.val+1)
  have hc : B.card ≤ 25*j.val := by
    refine card_biUnion_le.trans ((sum_le_sum (fun i _ => excluded_le hdeg hf (c i))).trans ?_)
    simp [Fin.card_Iio, mul_comm]
  have hlt : ∀ i ∈ S, i < p := fun i hi => (mem_Icc.mp hi).2.trans_lt hp
  have hs : (S.image (fun i : ℕ => (i : ZMod p))).card = S.card := by
    rw [card_image_iff]
    intro i hi k hk h
    have := congrArg ZMod.val h
    simpa [ZMod.val_natCast_of_lt (hlt i hi), ZMod.val_natCast_of_lt (hlt k hk)] using this
  have hcard : B.card < (S.image (fun i : ℕ => (i : ZMod p))).card := by
    rw [hs, show S = _ from rfl, Nat.card_Icc]
    omega
  obtain ⟨r, hr, hn⟩ := exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hr
  have hv := ZMod.val_natCast_of_lt (hlt m hm)
  refine ⟨m,⟨?_,?_⟩,hv.le.trans (mem_Icc.mp hm).2⟩
  · intro h
    rw [h,ZMod.val_zero] at hv
    exact (mem_Icc.mp hm).1.not_gt (by omega)
  · intro i hi
    by_contra h
    exact hn (mem_biUnion.mpr ⟨i,mem_Iio.mpr hi,mem_filter.mpr ⟨mem_univ _,h⟩⟩)

theorem greedy_exists (hdeg : f.natDegree = 5) (hf : f.eval 0 ≠ 0)
    (hp : 25 * ell p < p) : ∃ c, greedy f c := by
  let valid (c : Fin (ell p) → ZMod p) (j : Fin (ell p)) :=
    available f c j (c j) ∧ ∀ r, available f c j r → (c j).val ≤ r.val
  have prefix_ok (n : ℕ) (hn : n ≤ ell p) :
      ∃ c, ∀ j : Fin (ell p), j.val < n → valid c j := by
    induction n with
    | zero => exact ⟨fun _ => 0, fun j hj => by omega⟩
    | succ n ih =>
      obtain ⟨c,hc⟩ := ih (by omega)
      let j : Fin (ell p) := ⟨n,hn⟩
      have hj : j.val = n := rfl
      obtain ⟨x,hx,_⟩ := next_exists hdeg hf c j (by omega)
      let S := univ.filter (available f c j)
      obtain ⟨y,hy,hmin⟩ := exists_min_image S ZMod.val
        ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
      let d := Function.update c j y
      have hd (i : Fin (ell p)) (hi : i < j) : d i = c i := Function.update_of_ne hi.ne _ _
      have he (k : Fin (ell p)) (hk : k ≤ j) (r : ZMod p) :
          available f d k r ↔ available f c k r := by
        constructor
        · exact fun ⟨h,h'⟩ => ⟨h,fun i hi => by rw [← hd i (hi.trans_le hk)]; exact h' i hi⟩
        · exact fun ⟨h,h'⟩ => ⟨h,fun i hi => by rw [hd i (hi.trans_le hk)]; exact h' i hi⟩
      refine ⟨d,fun k hk => ?_⟩
      have hkj : k ≤ j := by omega
      rcases hkj.eq_or_lt with rfl|hlt
      · unfold valid
        rw [show d j = y from Function.update_self _ _ _, he j le_rfl]
        exact ⟨(mem_filter.mp hy).2,fun r h => hmin r (mem_filter.mpr
          ⟨mem_univ _,(he j le_rfl r).mp h⟩)⟩
      · unfold valid
        rw [hd k hlt, he k hkj]
        have hv := hc k (by omega)
        exact ⟨hv.1,fun r h => hv.2 r ((he k hkj r).mp h)⟩
  obtain ⟨c,hc⟩ := prefix_ok (ell p) le_rfl
  exact ⟨c,fun j => hc j j.isLt⟩

#print axioms greedy_exists
end CDHDLog.Character
