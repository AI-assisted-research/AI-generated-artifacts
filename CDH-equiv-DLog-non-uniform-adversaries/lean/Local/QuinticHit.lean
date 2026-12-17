import QuinticSpectrum

/-! A single eligible value of the two-count expression suffices.
The final selection specializes lean_formalizer's proof in Recovery.lean
to one fixed b, dropping the abundance argument. Provisional, lean_coder. -/
noncomputable section
namespace CDHDLog.Spectrum
open Filter Finset
open scoped Classical

def Hit : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
    ∃ (D : ZMod p) (_ : Fact (¬ IsSquare D)), ∃ m ∈ orders D, eligible b ((p:ℝ)^2) m

/-- Only one order per sufficiently large prime is needed. -/
theorem hit_iff_curves :
    Hit ↔ ∃ b : ℝ, 0 < b ∧ ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      ∃ (a : Fin 4 → ZMod p) (J : Jacobian (quintic a)), goodCurve b _ J := by
  constructor
  · rintro ⟨b,hb,h⟩
    refine ⟨b,hb,?_⟩
    filter_upwards [h,eventually_gt_atTop 2] with p hm hp
    intro inst
    obtain ⟨D,hD,he⟩ := hm
    exact (hit_iff D hp b).mp he
  · rintro ⟨b,hb,h⟩
    refine ⟨b,hb,?_⟩
    filter_upwards [h,eventually_gt_atTop 2] with p hm hp
    intro inst
    obtain ⟨D,hD⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by
      rw [ringChar.eq (ZMod p) p]; omega)
    let : Fact (¬ IsSquare D) := ⟨hD⟩
    exact ⟨D,this,(hit_iff D hp b).mpr hm⟩

theorem hit_of_corollary4 (h4 : Corollary4) (rh : RiemannHypothesis) : Hit := by
  obtain ⟨b,hb,ha⟩ := proposition2 rh
  exact hit_iff_curves.mpr ⟨b,hb,h4 b hb ha⟩

/-- The selection argument is uniform in the count and in the prime. -/
theorem select (b : ℝ) (hb : 0 < b) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      (∃ (D : ZMod p) (_ : Fact (¬ IsSquare D)), ∃ m ∈ orders D, eligible b ((p:ℝ)^2) m) →
        ∃ a : Fin 4 → ZMod p, Advised.Valid a := by
  filter_upwards [eventually_gt_atTop 2,character_estimates b hb,scale_transport b hb,
    lemma5 b hb (1/100) (by norm_num),large_cutoff] with p hp hchar hscale he hlarge
  intro inst h
  obtain ⟨D,hD,hm⟩ := h
  obtain ⟨a,J,hg⟩ := (hit_iff D hp b).mp hm
  obtain ⟨h₀,c,hh,hc,hu,hv⟩ := hchar a J hg
  let V := prelim (quintic a) h₀ \ bad J
  have hsmall : (bad J).card * 50 ≤ p := by
    have hh' : (exceptions J).ncard * 100 ≤ p := by
      have hR : ((exceptions J).ncard : ℝ) * 100 ≤ p := by linarith [he a J hg]
      exact_mod_cast hR
    have := bad_card J
    omega
  have hV : p ≤ 3 * V.card := by
    unfold V
    rw [card_sdiff]
    have := card_le_card (inter_subset_left (s₁ := bad J) (s₂ := prelim (quintic a) h₀))
    omega
  have cand : ∀ u ∈ V, candidate b h₀ u (misses (quintic a) c) := by
    intro u hmem
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hmem
    apply hscale a J hg h₀ c hh hc u h₁
    intro y hy
    by_contra hn
    exact h₂ (mem_biUnion.mpr ⟨((u : ZMod p)^2,y),Set.mem_toFinset.mpr ⟨hy,hn⟩,
      mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)
  obtain ⟨a',J',h',c',hc'⟩ := finish_coordinates b h₀ _ V
    (Nat.clog_pos (by decide) inst.out.one_lt) hlarge hu hV cand
  exact ⟨a',b,J',c',h',hc'⟩

open Machine Machine.Public Machine.Public.Explicit

/-- No hypothesis about the distribution of orders or the zeta function.
For every sufficiently long finite prefix, the *same* machine handles
every prime covered by that prefix or by the two-count test. -/
theorem supported (b : ℝ) (hb : 0 < b) :
    ∀ᶠ k : ℕ in atTop, ∀ p : ℕ, ∀ [Fact p.Prime],
      (k+2 < p → ∃ (D : ZMod p) (_ : Fact (¬ IsSquare D)),
        ∃ m ∈ orders D, eligible b ((p:ℝ)^2) m) →
      ∃ a : Fin 4 → ZMod p, (advice a).length = 4 * ell p ∧
        ∀ (P : Presentation p) (x : ZMod p), solvesLog P (Advised.code k) x (advice a)
          ((Advised.clock k).eval (ell p)) (queryFactor * ell p ^ 4) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_outer.and (select b hb))
  filter_upwards [eventually_ge_atTop N] with k hk
  intro p inst he
  by_cases hp : k+2 < p
  · obtain ⟨ho,hs⟩ := hN p (by omega)
    obtain ⟨a,ha⟩ := hs (he hp)
    exact ⟨a,advice_length _,Advised.correct k _ (fun _ => ⟨ho,ha⟩)⟩
  · exact ⟨0,advice_length _,Advised.correct k _ (fun h => (hp h).elim)⟩

theorem four_of_hit (h : Hit) : FourElements := by
  obtain ⟨b,hb,he⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  obtain ⟨k,hk,h⟩ := ((eventually_ge_atTop N).and (supported b hb)).exists
  refine ⟨Advised.code k,Advised.clock k,queryFactor,fun p hp => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  exact h p (fun hlarge => hN p (by omega))

#print axioms hit_iff_curves
#print axioms supported
#print axioms four_of_hit
end CDHDLog.Spectrum
