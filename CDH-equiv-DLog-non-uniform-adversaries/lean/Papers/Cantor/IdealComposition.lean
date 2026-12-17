import IdealUnique
import Composition

/-! Composition and reduction compute the unique reduced representative
of the product, independently of any chosen Jacobian. -/
noncomputable section
namespace CDHDLog.Divisor
open Polynomial Machine.CantorCode
variable {p : ℕ} [Fact p.Prime] {f : Pol p} {a b c : Reduced f}
    (hp : 2 < p) (hf : f.natDegree = 5) (hs : Squarefree f)
include hp hf hs

theorem composition_eq {z : Data p} (hz : z.valid a b) :
    rep a * rep b = line (embed f z.d) * pairId f (U z a.u b.u) (V z f a.u a.v b.u b.v) := by
  let := domain hf
  apply eq_of_size (embed_ne (mul_ne_zero a.monic.ne_zero b.monic.ne_zero)) (composition_le hz)
  · rw [size_mul,rep_size hp hs,rep_size hp hs,map_mul,line_mul]
  · have hd : z.d^2 ∣ a.u*b.u := by rw [sq]; exact mul_dvd_mul hz.2.1 hz.2.2.1
    have hu : z.d^2*U z a.u b.u = a.u*b.u :=
      EuclideanDomain.mul_div_cancel' (pow_ne_zero _ hz.1.ne_zero) hd
    rw [size_mul,size_real,size_pair hp hs (V_correct hz),← line_mul,← line_mul,
      ← map_mul,← map_mul,← sq,hu]

theorem cantor_same (hc : Cantor a b c) : Same (rep a * rep b) (rep c) := by
  let := domain hf
  obtain ⟨d,r,s,t,hd,hu,hw,hv,he,_,hr⟩ := hc
  let z : Data p := ⟨d,r,s,t⟩
  have hz : z.valid a b := ⟨hd,hu,hw,hv,he⟩
  have hr' : Reduce f (U z a.u b.u) (V z f a.u a.v b.u b.v) c := hr
  rw [composition_eq hp hf hs hz]
  have hm := (Same.principal (embed_ne (f:=f) hz.1.ne_zero)).mul
    (reduction_same hp hf hs hr' (U_monic hz))
  rwa [one_mul] at hm

theorem cantor_iff : Cantor a b c ↔ Same (rep a * rep b) (rep c) := by
  let := domain hf
  refine ⟨cantor_same hp hf hs,fun h => ?_⟩
  obtain ⟨d,hd⟩ := total hf a b
  have he := unique hp hf hs ((cantor_same hp hf hs hd).symm.trans h)
  rwa [← he]

theorem deterministic (a b : Reduced f) : ∃! c, Cantor a b c := by
  let := domain hf
  obtain ⟨c,hc⟩ := total hf a b
  exact ⟨c,hc,fun d hd => unique hp hf hs
    ((cantor_same hp hf hs hd).symm.trans (cantor_same hp hf hs hc))⟩

#print axioms deterministic
end CDHDLog.Divisor
