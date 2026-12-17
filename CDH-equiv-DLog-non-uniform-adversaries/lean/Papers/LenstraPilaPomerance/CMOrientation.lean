import CMPositive

/-! Characteristic roots and the two scalar values of the integral
positive element from HyperII, p. 36. -/
noncomputable section
namespace CDHDLog.HyperII
open Polynomial
open scoped ComplexConjugate
variable {p : ℕ} [Fact p.Prime] {a b : ℤ}

theorem CMRoots.complex (c : CMRoots p a b) :
    Quartet p a b (c.x:ℂ) (conj (c.x:ℂ)) (c.u:ℂ) (conj (c.u:ℂ)) := by
  rw [← c.first,← c.second]
  exact ⟨congrArg Subtype.val c.roots.xy,congrArg Subtype.val c.roots.uv,
    congrArg Subtype.val c.roots.sum,congrArg Subtype.val c.roots.prod⟩

theorem CMRoots.lengths (c : CMRoots p a b) :
    ‖(c.x:ℂ)‖ = Real.sqrt p ∧ ‖(c.y:ℂ)‖ = Real.sqrt p ∧
    ‖(c.u:ℂ)‖ = Real.sqrt p ∧ ‖(c.v:ℂ)‖ = Real.sqrt p := by
  have aux (z : ℂ) (h : z * conj z = p) : ‖z‖ = Real.sqrt p := by
    have hh := congrArg norm h
    rw [norm_mul,RCLike.norm_conj,Complex.norm_natCast,← sq] at hh
    rw [← hh,Real.sqrt_sq (norm_nonneg _)]
  rw [c.first,c.second,RCLike.norm_conj,RCLike.norm_conj]
  exact ⟨aux _ c.complex.xy,aux _ c.complex.xy,aux _ c.complex.uv,aux _ c.complex.uv⟩

theorem CMRoots.split (c : CMRoots p a b) :
    (quartic p a b).map (algebraMap ℤ Qbar) =
      (X-C c.x)*(X-C c.y)*(X-C c.u)*(X-C c.v) := by
  have hh := c.roots
  simp only [quartic,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,
    Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C]
  simp only [algebraMap_int_eq,Int.coe_castRingHom,Int.cast_natCast]
  rw [← hh.sum,← hh.prod,map_mul,map_add,map_add,map_add]
  have hx : (X-C c.x)*(X-C c.y) = X^2+C (p:Qbar)-(C c.x+C c.y)*X := by
    rw [← hh.xy,map_mul]; ring
  have hu : (X-C c.u)*(X-C c.v) = X^2+C (p:Qbar)-(C c.u+C c.v)*X := by
    rw [← hh.uv,map_mul]; ring
  rw [mul_assoc _ (X-C c.u),hx,hu]
  ring

def value (a : ℤ) (x y : ℂ) := (x-y)*(2*(x+y)-a)

def PositiveImaginary (z : ℂ) := z.re = 0 ∧ 0 < z.im

theorem CMRoots.orientation (c : CMRoots p a b) :
    PositiveImaginary (value a c.x c.y) ∧ PositiveImaginary (value a c.u c.v) := by
  obtain ⟨ha,_,_,_,h⟩ := Lattice.traces c
  rw [c.first,c.second]
  simp [PositiveImaginary,value]
  constructor
  · have := mul_pos c.upper (sub_pos.mpr h)
    nlinarith
  · have := mul_pos (neg_pos.mpr c.lower) (sub_pos.mpr h)
    nlinarith

#print axioms CMRoots.orientation
end CDHDLog.HyperII
