import PointIdentity
import WeilReduction

/-! The two point counts predicted by the quartic suffice.
HyperII.pdf, Lenstra, Pila and Pomerance (20010214), §§2–3.
The existence of a curve is a hypothesis. -/
noncomputable section
namespace CDHDLog.HyperII
open PointCount

def counts (p : ℕ) (a b : ℤ) (n₁ n₂ : ℕ) : Prop :=
  (n₁ : ℤ) = p + 1 - a ∧ (n₂ : ℤ) = (p:ℤ)^2 + 1 - a^2 + 2*b + 4*p

def PointRealization : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 8100 < p → ∀ a b : ℤ, regular p a b → Odd b →
    ∃ (D : ZMod p) (_ : Fact (¬ IsSquare D)) (f : Pol p),
      f.natDegree = 5 ∧ Squarefree f ∧
        counts p a b (Nat.card (Points f)+1) (Nat.card (Points (extend D f))+1)

theorem order_from_counts {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (D : ZMod p) [Fact (¬ IsSquare D)] (f : Pol p) (hs : Squarefree f) {a b : ℤ}
    (h : counts p a b (Nat.card (Points f)+1) (Nat.card (Points (extend D f))+1)) :
    (Nat.card (Reduced f) : ℤ) = order p a b := by
  have he := congrArg (Nat.cast : ℕ → ℤ) (point_identity D f hp hs)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,h.1,h.2] at he
  norm_num at he
  unfold order
  linarith only [he]

theorem odd_of_points (h : PointRealization) : OddRealization := by
  intro p inst hp a b hr hb
  obtain ⟨D,hD,f,hf,hs,hc⟩ := h p hp a b hr hb
  exact ⟨f,hf,hs,order_from_counts (by omega) D f hs hc⟩

theorem theorem1_of_pointcounts (h : PointRealization) : Theorem1 :=
  theorem1_of_odd_realization (odd_of_points h)

#print axioms theorem1_of_pointcounts
end CDHDLog.HyperII
