import Substitution
import Recovery

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
pp. 6–7. Transport of all preliminary scaling tests in Proposition 7.
-/
noncomputable section
namespace CDHDLog
open Polynomial Finset
variable {p : ℕ} [Fact p.Prime] {f g : Pol p}

def scaledCoeffs (a : Fin 4 → ZMod p) (m k : ZMod p) : Fin 4 → ZMod p :=
  fun i => k^2 * a i * m^i.val

theorem scaled_eq (a : Fin 4 → ZMod p) (m k : ZMod p) (htop : k^2*m^5 = 1) :
    quintic (scaledCoeffs a m k) = C k ^ 2 * (quintic a).comp (C m * X) := by
  have he : C k ^ 2 * C m ^ 5 = 1 := by rw [← map_pow, ← map_pow, ← map_mul, htop,map_one]
  simp only [quintic,scaledCoeffs,add_comp,mul_comp,pow_comp,C_comp,X_comp,map_mul,map_pow]
  norm_num
  linear_combination -X^5 * he

theorem good_scaled (J : Jacobian f) {b : ℝ} (hg : goodCurve b f J)
    {m k : ZMod p} (hm : m ≠ 0) (hk : k ≠ 0) (he : g = C k ^ 2 * f.comp (C m * X)) :
    goodCurve b g ((Change.scale m k hm hk he).jacobian J) := by
  let T := Change.scale m k hm hk he
  obtain ⟨hs,hn,⟨a,ha⟩,hrest⟩ := hg
  refine ⟨T.squarefree hs, fun x => ?_, ⟨T.pair a,T.generator J a ha⟩,?_⟩
  · rw [Change.eval_scale he]
    exact mul_ne_zero (pow_ne_zero _ hk) (hn _)
  · simpa only [Change.card] using hrest

/-- The order, generator, greedy list and failure-set inclusion transport
without an additional analytic estimate or assumption on coordinates. -/
theorem scale_transport : ScaleTransport := by
  intro b hb
  apply Filter.Eventually.of_forall
  intro p inst a J hg f h c hh hc u hu hgen
  let m := (u : ZMod p)^2
  let k := (u : ZMod p)⁻¹ ^ 5
  have hm : m ≠ 0 := pow_ne_zero _ u.ne_zero
  have hk : k ≠ 0 := pow_ne_zero _ (inv_ne_zero u.ne_zero)
  have htop : k^2*m^5 = 1 := by
    unfold k m
    rw [← pow_mul,← pow_mul,inv_pow]
    exact inv_mul_cancel₀ (pow_ne_zero 10 u.ne_zero)
  let a' := scaledCoeffs a m k
  let g := quintic a'
  have he : g = C k ^ 2 * f.comp (C m * X) := scaled_eq a m k htop
  let T := Change.scale m k hm hk he
  have hg' := good_scaled J hg hm hk he
  have h₀ : g.eval 0 = ↑(h / u^10) := by
    rw [Change.eval_scale he, mul_zero, ← hh]
    simp [k,← pow_mul, div_eq_mul_inv, mul_comm]
  have h₁ : g.eval 1 = k^2 * f.eval m := by rw [Change.eval_scale he, mul_one]
  obtain ⟨hsq,hshift⟩ := (mem_filter.mp hu).2
  refine ⟨a',T.jacobian J,c,hg',Change.greedy_scale hm hk he hc,h₀,hg'.2.1 1,?_,?_,?_,?_⟩
  · change IsSquare (g.eval 1)
    rw [h₁]
    exact (IsSquare.sq k).mul hsq
  · intro y hy
    change y^2 = g.eval 1 at hy
    rw [h₁] at hy
    have hh' : (y/k)^2 = f.eval m := by
      rw [div_pow,hy,mul_div_cancel_left₀ _ (pow_ne_zero _ hk)]
    apply Change.point_scale J hm hk he
    rw [mul_one]
    exact hgen _ hh'
  · change ∃ j : Fin (ell p), ¬ IsSquare (g.eval 0 + (j.val : ZMod p))
    rwa [h₀]
  · intro z hz
    refine mem_filter.mpr ⟨mem_univ _, fun i hsq' => hz i ?_⟩
    change IsSquare (g.eval (c i * (z : ZMod p)))
    rw [Change.eval_scale he,mul_left_comm]
    apply (IsSquare.sq k).mul
    simpa [m] using hsq'

#print axioms scale_transport
end CDHDLog
