import Cover
import Realization
import Selection
import Roots

/-! Conditional algebraic recovery, connecting §§3–5 of the manuscript.
The remaining analytic and geometric premises appear explicitly in
recovery. The result stops before compilation to the machine of Theorem 1.
-/
noncomputable section
namespace CDHDLog
open Filter Finset Circuits
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {f : Pol p}

/-- Exceptional inputs in equation (6). -/
def misses (f : Pol p) (c : Fin (ell p) → ZMod p) :=
  univ.filter (fun z : (ZMod p)ˣ => ∀ j, ¬IsSquare (f.eval (c j * (z : ZMod p))))

/-- Preliminary scalings before the point-order test. The square above u²
and the short nonsquare search are the two character-sum conditions. -/
def prelim (f : Pol p) (h : (ZMod p)ˣ) :=
  univ.filter (fun u : (ZMod p)ˣ =>
    IsSquare (f.eval ((u : ZMod p)^2)) ∧
    ∃ j : Fin (ell p), ¬IsSquare (((h / u^10 : (ZMod p)ˣ) : ZMod p) + j.val))

/-- The outstanding numerical consequences of the greedy construction
and Weil estimates, on the initial curve. Two-fifths suffices in place
of the manuscript's asymptotic one-half. -/
def CharacterEstimates : Prop :=
  ∀ b : ℝ, 0 < b → ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
    ∀ (a : Fin 4 → ZMod p) (J : Jacobian (quintic a)),
    goodCurve b _ J →
    let f := quintic a
    ∃ (h : (ZMod p)ˣ) (c : Fin (ell p) → ZMod p),
      (h : ZMod p) = f.eval 0 ∧ greedy f c ∧
      ((misses f c).card : ℝ) ≤ 3 * ell p * Real.sqrt p ∧
      2 * p ≤ 5 * (prelim f h).card

/-- The geometric scaling obligation from (7). For preliminary scalings
whose two points generate, transport the good curve, the generator, the
greedy list and exceptional inputs. No conclusion about covering all
hidden inputs or successful multipliers is included. -/
def ScaleTransport : Prop :=
  ∀ b : ℝ, 0 < b → ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
    ∀ (a : Fin 4 → ZMod p) (J : Jacobian (quintic a)),
    goodCurve b _ J →
    let f := quintic a
    ∀ (h : (ZMod p)ˣ) (c : Fin (ell p) → ZMod p),
      (h : ZMod p) = f.eval 0 → greedy f c →
      ∀ u ∈ prelim f h, (∀ y : ZMod p, y^2 = f.eval ((u : ZMod p)^2) →
        pointGenerates J ((u : ZMod p)^2) y) → candidate b h u (misses f c)

def bad (J : Jacobian f) : Finset (ZMod p)ˣ :=
  (exceptions J).toFinset.biUnion fun z =>
    univ.filter (fun u : (ZMod p)ˣ => (u : ZMod p)^2 = z.1)

theorem bad_card (J : Jacobian f) : (bad J).card ≤ (exceptions J).ncard * 2 := by
  unfold bad
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _z ∈ (exceptions J).toFinset, 2 := by
      apply sum_le_sum
      intro z _
      by_cases hz : z.1 = 0
      · simp [hz]
      let y : (ZMod p)ˣ := Units.mk0 _ hz
      have hx := le_trans (card_nthRoots_subgroup_units (Units.coeHom (ZMod p))
        Units.val_injective (by decide : 0 < 2) y) (Polynomial.card_nthRoots _ _)
      have eq (u : (ZMod p)ˣ) : (u : ZMod p)^2 = z.1 ↔ u^2 = y := by
        rw [Units.ext_iff]; rfl
      simpa only [eq] using hx
    _ = _ := by rw [sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card _]; congr 2; ext; simp

/-- The cutoff used in the explicit finite counting argument holds
eventually, since the fourth power of the logarithm is o(p). -/
theorem large_cutoff : ∀ᶠ n : ℕ in atTop, 100 * (1000 * ell n^2)^2 < n := by
  have hg := (Real.isLittleO_pow_log_id_atTop (n := 4)).bound
    (by norm_num : (0:ℝ) < 1 / 10000000000)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hg, eventually_ge_atTop 8]
    with n hs hn
  have hlo : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hl := Real.log_le_log (by norm_num : (0:ℝ)<2^3) (by norm_num; exact hn : (2:ℝ)^3 ≤ n)
  rw [Real.log_pow] at hl
  norm_num at hl
  have h₀ : 0 < ell n := Nat.clog_pos (by decide) (by omega)
  have he : (2:ℝ)^(ell n-1) < n := by
    exact_mod_cast Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (by omega : 1 < n)
  have hlog := Real.log_lt_log (by positivity) he
  rw [Real.log_pow, Nat.cast_sub h₀, Nat.cast_one] at hlog
  have hbound : (ell n : ℝ) ≤ 3 * Real.log n := by
    nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) (ell n)]
  simp only [id_eq, Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (by positivity :
    0 ≤ Real.log (n : ℝ)^4)] at hs
  have hh := pow_le_pow_left₀ (by positivity) hbound 4
  have hx : (100:ℝ) * (1000 * (ell n : ℝ)^2)^2 < n := by linarith
  exact_mod_cast hx

theorem proposition7_of_inputs (h4 : Corollary4) (hc : CharacterEstimates)
    (ht : ScaleTransport) : Proposition7 := by
  intro b hb h
  filter_upwards [h4 b hb h, hc b hb, ht b hb, lemma5 b hb (1/100) (by norm_num),
    large_cutoff] with p hex hchar hscale he hlarge
  intro inst
  obtain ⟨a,J,hg⟩ := hex
  obtain ⟨h₀,c,hh,hc',hu,hv⟩ := hchar a J hg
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
  apply finish_coordinates b h₀ _ V (Nat.clog_pos (by decide) inst.out.one_lt) hlarge hu hV
  intro u hmem
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hmem
  apply hscale a J hg h₀ c hh hc' u h₁
  intro y hy
  by_contra hn
  exact h₂ (mem_biUnion.mpr ⟨((u : ZMod p)^2,y),Set.mem_toFinset.mpr ⟨hy,hn⟩,
    mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)

/-- Conditional algebraic recovery. RH is used only via Proposition 2.
The advice is chosen before the representation, generator and challenge.
No compiler or time theorem for the forward machine is inferred here. -/
theorem recovery (rh : RiemannHypothesis) (analytic : Proposition2)
    (realization : LPP) (normalization : NormalizeQuintic)
    (estimates : CharacterEstimates) (transport : ScaleTransport) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      ∃ σ : Bits, σ.length = 4 * ell p ∧
        let f := quintic (parse p σ)
        ∃ (J : Jacobian f) (c : Fin (ell p) → ZMod p),
          goodCurve b f J ∧ (∀ d, greedy f d → d = c) ∧
          ∃ hc : coordinates J c, ∀ P : Presentation p,
            let r := Implicit.root P (f.eval 0)
            let hr := Implicit.root_correct P (f.eval 0) hc.2.2.2.2.1
            ∀ x : ZMod p, recover J (affine f 1 (r (f.eval 1)) (hr _ hc.2.2.1)) c r x = x := by
  obtain ⟨b,hb,ha⟩ := analytic rh
  have h4 := corollary4_of_realization realization normalization
  have h7 := proposition7_of_inputs h4 estimates transport
  exact ⟨b,hb,Implicit.recovery_with_roots h7 hb ha⟩

#print axioms recovery
end CDHDLog
