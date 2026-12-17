import Substitution
import Realization

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
p. 5. Turn an arbitrary quintic into a monic quintic with no quartic term,
preserving the entire reduced-pair law via the two affine substitutions.
-/
noncomputable section
namespace CDHDLog
open Polynomial
variable {p : ℕ} [Fact p.Prime] {f : Pol p}

private theorem monic_model (h : f.natDegree = 5) :
    ∃ (d k w r s t u : ZMod p), d ≠ 0 ∧ k ≠ 0 ∧
      X^5 + C w * X^4 + C r * X^3 + C s * X^2 + C t * X + C u =
        C k ^ 2 * f.comp (C d * X) := by
  let d := f.coeff 5
  let k := d⁻¹ ^ 3
  have hd : d ≠ 0 := by
    unfold d
    rw [← h,coeff_natDegree,leadingCoeff_ne_zero]
    intro he
    simp [he] at h
  have hk : k ≠ 0 := pow_ne_zero _ (inv_ne_zero hd)
  have he : C k ^ 2 * C d ^ 6 = 1 := by
    rw [← map_pow, ← map_pow, ← map_mul]
    unfold k
    rw [← pow_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero 6 hd),map_one]
  let a := fun i : ℕ => k^2 * f.coeff i * d^i
  refine ⟨d,k,a 4,a 3,a 2,a 1,a 0,hd,hk,?_⟩
  have hf : f = C (f.coeff 0) + C (f.coeff 1) * X + C (f.coeff 2) * X^2 +
      C (f.coeff 3) * X^3 + C (f.coeff 4) * X^4 + C d * X^5 := by
    simpa [d,Finset.sum_range_succ] using
      f.as_sum_range_C_mul_X_pow' (n := 6) (by omega)
  conv_rhs => rhs; lhs; rw [hf]
  simp only [a,add_comp,mul_comp,pow_comp,C_comp,X_comp,map_mul,map_pow]
  linear_combination -X^5 * he

private theorem depress (w r s t u : ZMod p) (hp : 5 < p) :
    ∃ (v : ZMod p) (a : Fin 4 → ZMod p),
      quintic a = (X^5 + C w * X^4 + C r * X^3 + C s * X^2 + C t * X + C u).comp (X + C v) := by
  have h5 : (5 : ZMod p) ≠ 0 := by
    have hh := ZMod.val_natCast_of_lt hp
    norm_num at hh
    intro he
    simp [he] at hh
  let v : ZMod p := -w / 5
  have hv : 5*v+w = 0 := by rw [show v = -w / 5 from rfl, mul_div_cancel₀ _ h5, neg_add_cancel]
  have he : (5 : Pol p) * C v + C w = 0 := by simpa [map_ofNat] using congrArg C hv
  let a₃ := 10*v^2 + 4*w*v + r
  let a₂ := 10*v^3 + 6*w*v^2 + 3*r*v + s
  let a₁ := 5*v^4 + 4*w*v^3 + 3*r*v^2 + 2*s*v + t
  let a₀ := v^5 + w*v^4 + r*v^3 + s*v^2 + t*v + u
  refine ⟨v,![a₀,a₁,a₂,a₃],?_⟩
  simp [map_ofNat,quintic,add_comp,mul_comp,pow_comp,a₀,a₁,a₂,a₃]
  linear_combination -X^4 * he

theorem normalize_quintic : NormalizeQuintic := by
  intro p inst hp f J hf hs
  obtain ⟨d,k,w,r,s,t,u,hd,hk,hg⟩ := monic_model hf
  obtain ⟨v,a,he⟩ := depress w r s t u hp
  let T := Change.scale d k hd hk hg
  let U := Change.translate v he
  exact ⟨a,U.jacobian (T.jacobian J), U.squarefree (T.squarefree hs),
    (U.card _).trans (T.card J)⟩

#print axioms normalize_quintic
end CDHDLog
