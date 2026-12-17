import WeilExceptions
import ClassOrders

/-! The odd orders from Proposition 2 require only existence of a single
quintic for each relevant ordinary regular Weil polynomial. The transfer
of eligible orders is adapted from Realization.lean. -/
noncomputable section
namespace CDHDLog.HyperII
open Filter

def OddRealization : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 8100 < p → ∀ a b : ℤ, regular p a b → Odd b →
    ∃ f : Pol p, f.natDegree = 5 ∧ Squarefree f ∧ (Nat.card (Reduced f) : ℤ) = order p a b

theorem corollary4_of_regular (realize : OddRealization) : Corollary4 := by
  intro b hb h
  obtain ⟨c,hc,he⟩ := h
  have grow : Tendsto (fun p : ℕ => (p : ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 8100, grow.eventually he,
    (Real.tendsto_log_atTop.comp grow).eventually (eventually_gt_atTop 1)]
    with p hp hcount hlog
  intro inst
  change 1 < Real.log ((p : ℝ)^2) at hlog
  obtain ⟨ms,hm,hsize⟩ := hcount
  obtain ⟨bad,hbad,hw⟩ := odd_orders p hp
  have hcard : bad.card < ms.card := by
    refine lt_of_le_of_lt hbad ?_
    have hl := Real.log_pos hlog
    have hu : 0 < Real.log ((p : ℝ)^2) := by linarith
    have hs := Real.one_lt_exp_iff.mpr (show
      0 < c * Real.log ((p : ℝ)^2) / Real.log (Real.log ((p : ℝ)^2)) by positivity)
    rw [Real.sqrt_sq (by positivity : 0 ≤ (p : ℝ))] at hsize
    have ht : (p : ℝ) < ms.card := (lt_mul_of_one_lt_right (by positivity) hs).trans_le hsize
    exact_mod_cast ht
  obtain ⟨m,hm₁,hm₂⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨hI,hodd,hsq,hpr⟩ := hm m hm₁
  obtain ⟨u,v,hr,hv,he⟩ := hw m hI hodd hm₂
  obtain ⟨F,hdeg,hfree,hc'⟩ := realize p hp u v hr hv
  let J := Divisor.jacobian (by omega) hdeg hfree
  let := J.finite
  have horder : cardJ J = m := by
    rw [he,Nat.card_eq_fintype_card] at hc'
    exact_mod_cast hc' 
  obtain ⟨a,J',hs,hj⟩ := normalize_quintic p (by omega) F J hdeg hfree
  have heq := hj.trans horder
  rw [← heq] at hI hodd hsq hpr
  refine ⟨a, J', hs, rootless J' hodd, cyclic_of_squarefree J' hsq, hodd, hsq, hI, ?_⟩
  intro q hq hd
  have hx := hpr q hq hd
  rw [Real.log_pow] at hx
  norm_num at hx
  constructor <;> linarith


theorem theorem1_of_odd_realization (realize : OddRealization) : Theorem1 := by
  refine ⟨fun rh => ?_,Machine.reverse⟩
  obtain ⟨b,hb,ha⟩ := proposition2 rh
  have h7 := proposition7_of_inputs (corollary4_of_regular realize) character_estimates scale_transport
  have h := Implicit.recovery_with_roots h7 hb ha
  refine forward_from_models hb ?_ implements_recovery
  filter_upwards [h] with p hp
  intro inst
  obtain ⟨σ,hs,J,c,hg,hu,hc,_⟩ := hp
  exact ⟨σ,hs,J,c,hg,hu,hc⟩

theorem theorem1_of_realization (realize : Realization) : Theorem1 :=
  theorem1_of_odd_realization (fun p _ hp a b hr _ => realize p hp a b hr)

#print axioms corollary4_of_regular
#print axioms theorem1_of_odd_realization
#print axioms theorem1_of_realization
end CDHDLog.HyperII
