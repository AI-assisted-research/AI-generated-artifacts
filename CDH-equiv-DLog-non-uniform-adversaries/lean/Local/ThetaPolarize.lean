import ThetaSecant

/-! Polarization of the addition law through linear reconstruction from the nodes. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

def samples (x y : Plane) (t : T2) := D.K (x+node c t) y * D.K (x-node c t) y

def polar (P Q : Dual v) : D.quadrics →ₗ[Res v] Res v where
  toFun h := h.val (P+Q) - h.val P - h.val Q
  map_add' f g := by simp; ring
  map_smul' r f := by simp; ring

theorem addition_polar (P Q : Dual v) :
    ∃ U : (T2 → Res v) →ₗ[Res v] Res v, ∀ x y, U (D.samples x y) =
      P (D.K (x+y)) * Q (D.K (x-y)) + P (D.K (x-y)) * Q (D.K (x+y)) := by
  obtain ⟨S,hS⟩ := D.sample.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr D.sample_inj)
  refine ⟨(D.polar P Q).comp S,fun x y => ?_⟩
  let f : D.quadrics := ⟨_,D.mono_mem (x+y) (x-y)⟩
  have he : D.samples x y = D.sample f := funext fun t => (D.k_mul x y (node c t)).symm
  have hl : S (D.sample f) = f := DFunLike.congr_fun hS f
  rw [he,LinearMap.comp_apply,hl]
  simp [polar,f,monomial]
  ring

section
open Polynomial
variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem eval_linear (U : (ι → K) →ₗ[K] K) (f : ι → K[X]) (u : K) :
    (∑ i, f i * C (U (Pi.single i 1))).eval u = U (fun i => (f i).eval u) := by
  rw [eval_finsetSum,← Finset.univ_sum_single (fun i => (f i).eval u),map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_mul,eval_C,← smul_eq_mul,← map_smul,← Pi.single_smul',smul_eq_mul,mul_one]

theorem extend_linear [Infinite K] (U V : (ι → K) →ₗ[K] K) (f : ι → K[X]) (r : K)
    (h : ∀ u, u ≠ r → U (fun i => (f i).eval u) + u * V (fun i => (f i).eval u) = 0) :
    U (fun i => (f i).eval r) + r * V (fun i => (f i).eval r) = 0 := by
  let g := (∑ i, f i * C (U (Pi.single i 1))) + X * (∑ i, f i * C (V (Pi.single i 1)))
  have he : (X-C r)*g = 0 := by
    apply Polynomial.funext
    intro u
    rw [eval_mul,eval_sub,eval_X,eval_C,eval_zero]
    by_cases hn : u = r
    · rw [hn,sub_self,zero_mul]
    dsimp only [g]
    rw [eval_add,eval_linear,eval_mul,eval_X,eval_linear,h u hn,mul_zero]
  have hg := (mul_eq_zero.mp he).resolve_left (X_sub_C_ne_zero _)
  have hh : g.eval r = 0 := by rw [hg,eval_zero]
  dsimp only [g] at hh
  rwa [eval_add,eval_linear,eval_mul,eval_X,eval_linear] at hh
end

#print axioms addition_polar
#print axioms extend_linear

end Normalized
end CDHDLog.HyperII.Series
