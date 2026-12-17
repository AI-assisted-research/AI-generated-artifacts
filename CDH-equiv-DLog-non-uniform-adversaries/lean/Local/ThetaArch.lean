import ThetaTraceForm
import ThetaAverage

/-! Evaluation of the infinite-place factor in the trace. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

open Complex MeasureTheory

def adjust (p : ℕ) (a b : ℤ) := (p:ℤ)-a^2+b-2*a

theorem conj_sq {x : ℂ} {t : ℝ} {p : ℕ} (ht : x + conj x = t)
    (hx : x * conj x = p) : (conj x)^2 = (t:ℂ)^2 - (t:ℂ)*x - p := by
  rw [← ht,← hx]; ring

variable {p : ℕ} [Fact p.Prime] {a b : ℤ} (c : CMRoots p a b)

def archL := part p (left c / gap c) c.x
def archR := part p (-(right c) / gap c) c.u

theorem validL (hb : b ≠ 0) : 0 < (Complex.ofReal (left c / gap c)*(c.x:ℂ)^2).im :=
  part_pos rfl (traces_ne c hb).1 (gap_pos c) c.upper
theorem validR (hb : b ≠ 0) : 0 < (Complex.ofReal (-(right c) / gap c)*(c.u:ℂ)^2).im :=
  part_pos' rfl (traces_ne c hb).2 (gap_pos c) c.lower

theorem arch_eval (hb : b ≠ 0) :
    Integrable (arch c) ∧ (∫ x, arch c x) =
    ((∫ x, archL c x) * (∫ x, archR c x)) / (gap c:ℂ) := by
  have he : arch c = fun q => archL c (ev (left c) q) * archR c (ev (right c) q) :=
    funext (arch_split c)
  rw [he,gap_eq,Complex.ofReal_sub]
  exact separate_integral (sub_pos.mp (gap_pos c)) (bell_cont _ _) (bell_cont _ _)
    (bell_int (validL c hb) _) (bell_int (validR c hb) _)

theorem term_origin : term c 0 0 = ray
    ((((left c:ℂ)^2*c.x - (right c:ℂ)^2*c.u) / (gap c:ℂ) + 2*a)/4) := by
  simp only [term,harm,mode_one,map_zero,zero_add,lin_zero',tau_def]
  congr 1; simp [eps,ev,pair,d]; ring

theorem correction :
    ray (-Complex.ofReal (left c / gap c)*(conj (c.x:ℂ))^2/2) *
    ray (-Complex.ofReal (-right c / gap c)*(conj (c.u:ℂ))^2/2) =
    term c 0 0 ^ 2 * phase ((adjust p a b : ℝ)/2) := by
  rw [← ray_add,term_origin,← ray_nmul,phase,← ray_add,
    conj_sq (left_add c) c.complex.xy,conj_sq (right_add c) c.complex.uv]
  have h₁ : (a:ℂ) = left c + (right c:ℂ) := by exact_mod_cast (trace_sum c).symm
  have h₂ : (b:ℂ) = left c * (right c:ℂ) := by exact_mod_cast (trace_prod c).symm
  have hg : (gap c:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (gap_pos c).ne'
  congr 1
  unfold adjust; push_cast
  rw [h₁,h₂]; field_simp
  rw [gap_eq,Complex.ofReal_sub]; ring

theorem arch_sq (hb : b ≠ 0) :
    (∫ x, arch c x)^2 = (term c 0 0 ^ 2 * phase ((adjust p a b : ℝ)/2)) /
      ((b:ℂ)*((c.x:ℂ)*c.u)^2) := by
  rw [(arch_eval c hb).2,div_pow,mul_pow,archL,archR,part_sq (validL c hb) c.complex.xy,
    part_sq (validR c hb) c.complex.uv,← correction,mul_mul_mul_comm]
  have h₁ := Complex.ofReal_ne_zero.mpr (traces_ne c hb).1
  have h₂ := Complex.ofReal_ne_zero.mpr (traces_ne c hb).2
  have hg := Complex.ofReal_ne_zero.mpr (gap_pos c).ne'
  have he : (b:ℂ) = left c * (right c:ℂ) := by exact_mod_cast (trace_prod c).symm
  rw [div_mul_div_comm,I_mul_I,he,Complex.ofReal_div,Complex.ofReal_div,Complex.ofReal_neg]
  field_simp

#print axioms arch_sq
end CDHDLog.HyperII.Series
