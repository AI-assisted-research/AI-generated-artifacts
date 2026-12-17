import ThetaGauge

/-! Products of translated theta sections and the operators on them.
The translations in a product need only have zero weighted sum. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
variable {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    {f g : Plane → ℂ} {m n : ℕ}

theorem level_move_iff (hf : Hol c n f) : Level c n f ↔
    ∀ l x, move c n (lat c l) f x = sign a l ^ n * f x := by
  constructor
  · intro h l x
    rw [move,h.period,form_swap c (lat c l) x,phase_neg,inv_pow,mul_pow,← mul_assoc,
      inv_mul_cancel_left₀ (pow_ne_zero n (phase_ne _))]
  intro h
  refine ⟨hf,fun x l => ?_⟩
  have he := h l x
  rw [move,form_swap c (lat c l) x,phase_neg,inv_pow] at he
  rw [mul_pow,mul_assoc,← he,mul_inv_cancel_left₀ (pow_ne_zero _ (phase_ne _))]

theorem Level.act (hf : Level c n f) (l : Lat) (x : Plane) :
    move c n (lat c l) f x = sign a l ^ n * f x := (level_move_iff hf.hol).mp hf l x

theorem Level.translate (hf : Level c n f) {t : Plane} {k : Lat} (ht : n • t = lat c k) :
    Level c n (move c n t f) := by
  apply (level_move_iff (hf.hol.translate t)).mpr
  intro l x
  have he : phase (form c t (lat c l))^(2*n) = 1 := by
    rw [pow_mul',← phase_nmul,← form_nsmul,ht,form_lat,phase_int_sq]
  rw [move_swap,he,one_mul,move,hf.act,move,mul_left_comm]

theorem Level.sum {ι : Type} {s : Finset ι} {g : ι → Plane → ℂ}
    (h : ∀ i ∈ s, Level c n (g i)) : Level c n (fun x => ∑ i ∈ s, g i x) := by
  refine ⟨Hol.sum (fun i hi => (h i hi).hol),fun x l => ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => (h i hi).period x l

theorem Level.smul (hf : Level c n f) (u : ℂ) : Level c n (fun x => u*f x) := by
  exact ⟨hf.hol.const_mul u,fun x l => by rw [hf.period,mul_left_comm]⟩

theorem Level.pow (hf : Level c n f) (k : ℕ) : Level c (n*k) (fun x => f x ^ k) := by
  exact ⟨hf.hol.pow k,fun x l => by rw [hf.period,pow_mul,mul_pow]⟩

theorem Level.product (hf : Level c 1 f) (hg : Level c 1 g) (k : ℕ)
    (t u : Plane) (he : t + k • u = 0) :
    Level c (k+1) (fun x => f (x+t) * g (x+u)^k) := by
  have H (z : Plane) : phase (form c t z) * phase (form c u z)^k = 1 := by
    rw [← phase_nmul,← form_nsmul,← phase_add,← form_add,he,form_zero,phase_zero]
  constructor
  · have hh := (hf.hol.translate t).mul ((hg.hol.translate u).pow k)
    rw [one_mul,add_comm] at hh
    convert hh using 1
    funext x
    simp only [move,pow_one,mul_pow]
    linear_combination -(f (x+t) * g (x+u)^k) * H x
  · intro x l
    rw [add_right_comm x _ t,add_right_comm x _ u,hf.period,hg.period,
      form_add,form_add,phase_add,phase_add,pow_one,pow_one,mul_pow,mul_pow,mul_pow,pow_succ]
    linear_combination (phase (form c x (lat c l)) ^ k * phase (form c x (lat c l)) *
      sign a l ^ k * sign a l * f (x+t) * g (x+u)^k) * H (lat c l)

theorem Level.pull {L : Plane →ₗ[ℂ] Plane} (hf : Level c 1 f) (hp : Odd p)
    (hw : ∀ x, wt c (L x) = wt c x ^ p)
    (hs : ∀ x y, form c (L x) (L y) = p * form c x y)
    (hl : ∀ z, ∃ l, L (lat c z) = lat c l ∧ sign a l = sign a z) :
    Level c p (fun x => f (L x)) := by
  constructor
  · apply hol_of_eq ((show Differentiable ℂ _ from hf.hol).comp
      (LinearMap.toContinuousLinearMap L).differentiable)
    intro x; simp [hw]
  · intro x z
    obtain ⟨l,he,ha⟩ := hl z
    rw [map_add,he,hf.period,pow_one,ha,← he,hs,phase_nmul,mul_pow,sign_odd_pow hp]

theorem Level.pullF (hf : Level c 1 f) (hp : Odd p) (ha : Odd a) (hb : Odd b) :
    Level c p (fun x => f (frob c x)) :=
  hf.pull hp (wt_f c) (form_f c) (fun z => ⟨_,lat_f c z,sign_f hp ha hb z⟩)

theorem Level.pullV (hf : Level c 1 f) (hp : Odd p) (ha : Odd a) (hb : Odd b) :
    Level c p (fun x => f (versch c x)) :=
  hf.pull hp (wt_v c) (form_v c) (fun z => ⟨_,lat_v c z,sign_v hp ha hb z⟩)

#print axioms Level.product
end CDHDLog.HyperII.Series
