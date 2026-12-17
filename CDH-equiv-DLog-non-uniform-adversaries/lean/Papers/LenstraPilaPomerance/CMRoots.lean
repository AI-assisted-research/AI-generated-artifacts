import ComplexPairs

/-! A compatible choice of complex orientation, algebraic roots,
p-adic embedding and simple positive powers for a single quartic. -/
noncomputable section
namespace CDHDLog.HyperII
open scoped ComplexConjugate
open Polynomial
abbrev Qbar := algebraicClosure ℚ ℂ
variable {p : ℕ} [Fact p.Prime] {a b : ℤ}

structure CMRoots (p : ℕ) [Fact p.Prime] (a b : ℤ) where
  x : Qbar
  y : Qbar
  u : Qbar
  v : Qbar
  roots : Quartet p a b x y u v
  first : (y : ℂ) = conj (x : ℂ)
  second : (v : ℂ) = conj (u : ℂ)
  upper : 0 < (x : ℂ).im
  lower : (u : ℂ).im < 0
  ordered : (u : ℂ).re < (x : ℂ).re
  place : Place p x y u v
  powers : ∀ n : ℕ, 0 < n → (minpoly ℚ (x^n)).natDegree = 4
  simple : (quartic p a b).map (algebraMap ℤ ℚ) = minpoly ℚ x

theorem cm_roots (hr : regular p a b) : Nonempty (CMRoots p a b) := by
  obtain ⟨x,u,h,hx,hu,hux⟩ := complex_roots hr
  have asAlg {x y u v : ℂ} (hh : Quartet p a b x y u v) : x ∈ Qbar :=
    hh.integral.tower_top (A:=ℚ)
  let X : Qbar := ⟨x,asAlg h⟩
  let Y : Qbar := ⟨conj x,asAlg (y:=x) (u:=u) (v:=conj u)
    ⟨by rw [mul_comm,h.xy],h.uv,by rw [add_comm (conj x),h.sum],by rw [add_comm (conj x),h.prod]⟩⟩
  have h' : Quartet p a b u (conj u) x (conj x) :=
    ⟨h.uv,h.xy,by rw [add_comm,h.sum],by rw [mul_comm,h.prod]⟩
  let U : Qbar := ⟨u,asAlg h'⟩
  let V : Qbar := ⟨conj u,asAlg (y:=u) (u:=x) (v:=conj x)
    ⟨by rw [mul_comm,h.uv],h.xy,by rw [add_comm (conj u),h'.sum],by rw [add_comm (conj u),h'.prod]⟩⟩
  have hh : Quartet p a b X Y U V := by
    constructor
    · exact Subtype.ext h.xy
    · exact Subtype.ext h.uv
    · exact Subtype.ext h.sum
    · exact Subtype.ext h.prod
  exact ⟨⟨X,Y,U,V,hh,rfl,rfl,hx,hu,hux,hh.place hr,fun n hn =>
    (hh.field hr hn).2,hh.minimal hr⟩⟩

#print axioms cm_roots
end CDHDLog.HyperII
