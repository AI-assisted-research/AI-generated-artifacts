import Curves

/-!
Lenstra, Pila and Pomerance, A hyperelliptic smoothness test, II,
version 20010214, HyperII.pdf SHA-256
7b3c324be30901f6aea32087c9a8a842d175bba3fbce4c5926a5f7f71875fdd0,
pp. 6–9, 29–30. Parameter tests for an ordinary regular quartic with
odd trace. The final statement isolates the geometric existence consequence
needed from Propositions 2.2 and 2.3, expressed on reduced representatives.
-/
noncomputable section
namespace CDHDLog.HyperII
open Polynomial

def quartic (p : ℕ) (a b : ℤ) : Polynomial ℤ :=
  (X^2+C (p:ℤ))^2-C a*X*(X^2+C (p:ℤ))+C b*X^2

def order (p : ℕ) (a b : ℤ) := ((p:ℤ)+1)^2-a*((p:ℤ)+1)+b

theorem at_one (p : ℕ) (a b : ℤ) : (quartic p a b).eval 1 = order p a b := by
  simp [quartic,order,add_comm]

def regular (p : ℕ) (a b : ℤ) : Prop :=
  Odd a ∧ ¬ (p:ℤ) ∣ b ∧
  2*|(a:ℝ)| * Real.sqrt p-4*p ≤ (b:ℝ) ∧ (b:ℝ) ≤ (a:ℝ)^2/4 ∧
  (a:ℝ)^2/4 ≤ 4*p ∧
  ¬ IsSquare (a^2-4*b) ∧ ¬ IsSquare ((b+4*(p:ℤ))^2-4*(p:ℤ)*a^2)

def Realization : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 8100 < p → ∀ a b : ℤ, regular p a b →
    ∃ f : Pol p, f.natDegree = 5 ∧ Squarefree f ∧ (Nat.card (Reduced f) : ℤ) = order p a b

end CDHDLog.HyperII
