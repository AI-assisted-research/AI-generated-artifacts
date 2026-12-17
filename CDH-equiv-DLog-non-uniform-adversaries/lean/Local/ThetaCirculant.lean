import ThetaPrincipalUnits

/-! A trace of unit size certifies that a whole family of translates
is independent after reduction. The inverse follows from taking a p-th
power of the convolution operator. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Finset
variable {G k : Type} [AddCommGroup G] [Field k]
    {p : ℕ} [hp : Fact p.Prime]

def shift (i : G) : Module.End k (G → k) where
  toFun f j := f (i+j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shift_pow (i : G) (n : ℕ) :
    (shift i : Module.End k (G → k))^n = shift (n • i) := by
  induction n with
  | zero =>
    ext a j
    simp [shift]
  | succ n ih =>
    rw [pow_succ,ih,succ_nsmul]
    ext a j
    simp [Module.End.mul_apply,shift,add_comm i,add_assoc]

theorem shift_comm (i j : G) :
    Commute (shift i : Module.End k (G → k)) (shift j) := by
  unfold Commute SemiconjBy
  ext a t
  change a (j+(i+t)) = a (i+(j+t))
  rw [add_left_comm]

variable [Fintype G]

theorem convolution [CharP k p] (he : ∀ i : G, p • i = 0)
    (b : G → k) (s : Finset G) :
    (∑ i ∈ s, b i • (shift i : Module.End k (G → k)))^p = (∑ i ∈ s, b i)^p •
      (1 : Module.End k (G → k)) := by
  classical
  let R := Module.End k (G → k)
  let : CharP R p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast (algebraMap k R),CharP.cast_eq_zero k p,map_zero])
  induction s using Finset.induction_on with
  | empty => simp [hp.out.ne_zero]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,add_pow_char,add_smul,
      add_pow_char_of_commute p (Commute.sum_right _ _ _ (fun j _ =>
        ((shift_comm i j).smul_left (b i)).smul_right (b j))),ih,smul_pow,shift_pow,he]
    have h : (shift (0:G) : Module.End k (G → k)) = 1 := by ext a j; simp [shift]
    rw [h]

theorem circulant [CharP k p] (he : ∀ i : G, p • i = 0)
    (a b : G → k) (hb : ∑ i, b i ≠ 0) (h : ∀ j, ∑ i, a i * b (i+j) = 0) :
    a = 0 := by
  let L : Module.End k (G → k) := ∑ i, b i • (shift i : Module.End k (G → k))
  have hz : L a = 0 := by
    funext j
    simp only [L,LinearMap.sum_apply,Finset.sum_apply,LinearMap.smul_apply,Pi.smul_apply,
      smul_eq_mul,Pi.zero_apply]
    rw [← h (-j)]
    apply Fintype.sum_equiv (Equiv.addRight j)
    intro i
    change b i * a (i+j) = a (i+j) * b (i+j + -j)
    rw [add_neg_cancel_right,mul_comm]
  have hpow : (L^p) a = 0 := by
    rw [← Nat.sub_add_cancel hp.out.one_le,pow_succ,Module.End.mul_apply,hz,map_zero]
  rw [show L^p = _ from convolution he b univ,LinearMap.smul_apply,Module.End.one_apply] at hpow
  exact (smul_eq_zero.mp hpow).resolve_left (pow_ne_zero _ hb)

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}

theorem coefficients_lt (hs : v p < 1) (he : ∀ i : G, p • i = 0)
    (a b : G → ℂ) (hb : ∀ i, v (b i) ≤ 1) (ht : v (∑ i, b i) = 1)
    {r : Γ} (hr : 0 < r) (ha : ∀ j, v (∑ i, a i * b (i+j)) < r) :
    ∀ i, v (a i) < r := by
  let := char_res v hs
  obtain ⟨m,_,hm⟩ := exists_max_image univ (fun i => v (a i)) univ_nonempty
  have H (i) := hm i (mem_univ i)
  by_contra! h
  obtain ⟨i,hi⟩ := h
  have hu := hi.trans (H i)
  have hn := (hr.trans_le hu).ne'
  have hsum : ∑ i, red v (b i) ≠ 0 := by
    rw [red,← reduce_sum (fun i _ => hb i)]
    exact (lead_ne one_ne_zero).mpr ht
  have hzero := circulant he (fun i => lead v (v (a m)) (a i)) (fun i => red v (b i)) hsum
  have hc : ∀ j, ∑ i, lead v (v (a m)) (a i) * red v (b (i+j)) = 0 := by
    intro j
    have hu' := lead_small ((ha j).trans_le hu)
    rw [reduce_sum] at hu'
    · refine (sum_congr rfl fun i _ => ?_).trans hu'
      simpa only [mul_one,red] using (lead_mul (H i) (hb (i+j))).symm
    · intro i _
      rw [map_mul]
      exact (mul_le_of_le_one_right zero_le (hb _)).trans (H _)
  exact (lead_ne hn).mpr rfl (congrFun (hzero hc) m)

#print axioms coefficients_lt
end CDHDLog.HyperII.Series
