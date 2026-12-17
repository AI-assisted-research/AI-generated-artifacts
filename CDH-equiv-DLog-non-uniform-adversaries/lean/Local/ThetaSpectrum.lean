import ThetaRealize
import QuinticExceptions

/-! The geometric theorem gives precisely the sparse-exception estimate
needed for selection. The upper bound on the prime factors excludes the
characteristic. The transfer uses the existing odd-order construction
and the normalization of a general quintic. -/
noncomputable section
namespace CDHDLog.Spectrum
open Filter HyperII

theorem log_four : ∀ᶠ p : ℕ in atTop, Real.log p ^ 4 < (p:ℝ) := by
  have he := (Real.isLittleO_pow_exp_atTop (n:=4)).bound (by norm_num : (0:ℝ)<1/2)
  filter_upwards [eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually he] with p hp h
  have hn : (0:ℝ) < p := by exact_mod_cast hp
  change ‖Real.log p ^ 4‖ ≤ (1/2:ℝ)*‖Real.exp (Real.log p)‖ at h
  rw [Real.exp_log hn,Real.norm_of_nonneg hn.le,Real.norm_of_nonneg (by positivity)] at h
  linarith

theorem prime_to_char {p m : ℕ} [hp : Fact p.Prime] {b : ℝ} (hl : Real.log p ^ 4 < (p:ℝ))
    (hm : eligible b ((p:ℝ)^2) m) : ¬ p ∣ m := by
  intro hd
  have hu := (hm.2.2.2 p hp.out hd).2
  rw [Real.log_pow] at hu
  norm_num at hu
  linarith

theorem mem_regular {p : ℕ} [Fact p.Prime] (D : ZMod p) [Fact (¬ IsSquare D)]
    (hp : 8100 < p) {a b : ℤ} (hr : regular p a b) (hb : Odd b) {m : ℕ}
    (he : order p a b = m) (ho : Odd m) (hn : ¬ p ∣ m) : m ∈ orders D := by
  obtain ⟨f,hf,hs,hm⟩ := Series.Normalized.realize hp hr hb he ho hn
  let J := Divisor.jacobian (by omega) hf hs
  let := J.finite
  obtain ⟨a,J',hs',he'⟩ := normalize_quintic p (by omega) _ J hf hs
  exact (mem_iff D (by omega) m).mpr ⟨a,J',hs',he'.trans (Nat.card_eq_fintype_card.symm.trans hm)⟩

theorem sparse : Sparse := by
  intro b _ ε he
  have grow : Tendsto (fun p : ℕ => (p : ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 8100,log_four,
    (Real.tendsto_log_atTop.comp grow).eventually (eventually_gt_atTop 1)] with p hp hlog hl
  intro inst D hd
  obtain ⟨E,hE,hf⟩ := odd_orders p hp
  refine ⟨E,?_,?_⟩
  · change 1 < Real.log ((p : ℝ)^2) at hl
    have hu := Real.log_pos hl
    have hv : 0 < Real.log ((p:ℝ)^2) := by linarith
    have hε := Real.one_lt_exp_iff.mpr (show
        0 < ε * Real.log ((p:ℝ)^2) / Real.log (Real.log ((p:ℝ)^2)) by positivity)
    exact lt_of_le_of_lt (by exact_mod_cast hE : (E.card:ℝ) ≤ p)
      (lt_mul_of_one_lt_right (by positivity) hε)
  · intro m hm hn
    obtain ⟨a,b,hr,hb,ho⟩ := hf m hm.1 hm.2.1 hn
    exact mem_regular D hp hr hb ho hm.2.1 (prime_to_char hlog hm)

#print axioms sparse
end CDHDLog.Spectrum
