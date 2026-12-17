import QuinticHit

/-! A weaker distribution estimate than the cited Theorem 1.1 suffices.
Only the missing eligible values are counted. The allowed exception
bound uses Proposition 2's scale. Provisional, lean_coder. -/
noncomputable section
namespace CDHDLog.Spectrum
open Filter HyperII

/-- Missing orders need only be sparse among eligible integers. There
is no lower bound on the number of polynomials attaining a value. -/
def Sparse : Prop :=
  ∀ b : ℝ, 0 < b → ∀ ε : ℝ, 0 < ε → ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
    ∀ (D : ZMod p) [Fact (¬ IsSquare D)], ∃ E : Finset ℕ,
      (E.card : ℝ) < p * Real.exp (ε * Real.log ((p:ℝ)^2) / Real.log (Real.log ((p:ℝ)^2))) ∧
        ∀ m : ℕ, eligible b ((p:ℝ)^2) m → m ∉ E → m ∈ orders D

private theorem grow : Tendsto (fun p : ℕ => (p : ℝ)^2) atTop atTop :=
  (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop

theorem sparse_of_lpp (h : LPP) : Sparse := by
  intro b _ ε he
  filter_upwards [eventually_gt_atTop 8100,
    (Real.tendsto_log_atTop.comp grow).eventually (eventually_gt_atTop 1)] with p hp hl
  intro inst D hd
  obtain ⟨E,hE,hf⟩ := h p hp
  refine ⟨E,?_,?_⟩
  · change 1 < Real.log ((p : ℝ)^2) at hl
    have hu := Real.log_pos hl
    have hv : 0 < Real.log ((p:ℝ)^2) := by linarith
    have hε := Real.one_lt_exp_iff.mpr (show
        0 < ε * Real.log ((p:ℝ)^2) / Real.log (Real.log ((p:ℝ)^2)) by positivity)
    exact lt_of_le_of_lt (by exact_mod_cast hE : (E.card:ℝ) ≤ p)
      (lt_mul_of_one_lt_right (by positivity) hε)
  · intro m hm hn
    obtain ⟨f,J,hg,hs,hj⟩ := hf m hm.1 hn
    obtain ⟨a,J',hs',he'⟩ := normalize_quintic p (by omega) _ J hg hs
    exact (mem_iff D (by omega) _).mpr ⟨a,J',hs',he'.trans hj⟩

/-- The gap between the analytic lower bound and the missing orders
places at least one reachable order in the required prime window. -/
theorem corollary4_of_sparse (h : Sparse) : Corollary4 := by
  intro b hb hmany
  obtain ⟨c,hc,he⟩ := hmany
  filter_upwards [eventually_gt_atTop 2,grow.eventually he,h b hb c hc] with p hp hm hs
  intro inst
  obtain ⟨D,hD⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by
    rw [ringChar.eq (ZMod p) p]; omega)
  let : Fact (¬ IsSquare D) := ⟨hD⟩
  obtain ⟨E,hE,hf⟩ := hs D
  obtain ⟨ms,hm,hsize⟩ := hm
  rw [Real.sqrt_sq (by positivity : 0 ≤ (p:ℝ))] at hsize
  have hcard : E.card < ms.card := by exact_mod_cast hE.trans_le hsize
  obtain ⟨m,hm₁,hm₂⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  exact (hit_iff D hp b).mp ⟨m,hf m (hm m hm₁) hm₂,hm m hm₁⟩

theorem hit_of_sparse (h : Sparse) (rh : RiemannHypothesis) : Hit :=
  hit_of_corollary4 (corollary4_of_sparse h) rh

#print axioms sparse_of_lpp
#print axioms corollary4_of_sparse
#print axioms hit_of_sparse
end CDHDLog.Spectrum
