import ThetaDivisor
import GeometricTransfer

/-! Recover the two point counts from the orders of the two fixed
groups on the surface. The embedding may commute with Frobenius up to
a translation. In particular it need not send a rational point to 0. -/
noncomputable section
namespace CDHDLog.HyperII.Theta
open CDHDLog.HyperII.Lattice
variable {C A : Type} [AddCommGroup A] {bar s : C → C} {F : A →+ A}
variable {p : ℕ} [Fact p.Prime] {a b : ℤ}

theorem order_odd (hp : 8100 < p) (a : ℤ) (hb : Odd b) : Odd (order p a b) := by
  have hp' : Odd p := (Fact.out : Nat.Prime p).odd_of_ne_two (by omega)
  have he := ((Int.odd_coe_nat _).mpr hp').add_odd odd_one
  unfold order
  rw [sq]
  exact ((he.mul_left _).sub (he.mul_left _)).add_odd hb

omit [Fact p.Prime] in
theorem solve_counts {n m t : ℕ}
    (h : n + m = 2*(p+1))
    (h₁ : (n:ℤ)^2 + t + 2 = n + m + 2*order p a b)
    (h₂ : (m:ℤ)^2 + t + 2 = m + n + 2*order p (-a) b) :
    counts p a b n t := by
  have h' : (n:ℤ) + m = 2*((p:ℤ)+1) := by exact_mod_cast h
  unfold order at h₁ h₂
  have he : (n:ℤ) = p+1-a := by
    apply mul_right_cancel₀ (show (4:ℤ)*(p+1) ≠ 0 by positivity)
    linear_combination h₁ - h₂ + (2*(p:ℤ)+2-(n:ℤ)+m)*h'
  refine ⟨he,?_⟩
  rw [he] at h₁ h'
  linear_combination h₁ + h'

namespace Divisor
variable (D : Divisor bar A)

def Compatible (s : C → C) (F : A →+ A) :=
  ∀ x y, D.u (s x) - D.u (s y) = F (D.u x - D.u y)

theorem twist (h : D.Compatible s F) :
    D.Compatible (bar ∘ s) (-F) := by
  intro x y
  simp only [Function.comp_apply,D.reflect,AddMonoidHom.neg_apply,← h x y]
  abel

theorem equivariant (hc : Function.Commute s bar) (h : D.Compatible s F) :
    D.sums.Equivariant s F := by
  intro x y
  have he := h x (bar y)
  rw [hc y,D.reflect,D.reflect,sub_sub_eq_add_sub,sub_sub_eq_add_sub] at he
  exact he

theorem formula (hp : 8100 < p) (hb : Odd b) (hc : Function.Commute s bar)
    (h : D.Compatible s F) (e : (Nat.card (Fix F):ℤ) = order p a b)
    [Finite (Fix s)] [Finite (Fix (bar ∘ s))] [Finite (Fix (s ∘ s))] :
    (Nat.card (Fix s):ℤ)^2 + Nat.card (Fix (s ∘ s)) + 2 =
      Nat.card (Fix s) + Nat.card (Fix (bar ∘ s)) + 2*order p a b := by
  have ho : Odd (Nat.card (Fix F)) := (Int.odd_coe_nat _).mp (e.symm ▸ order_odd hp a hb)
  let : Finite (Fix F) := Nat.finite_of_card_ne_zero (by obtain ⟨k,hk⟩ := ho; omega)
  rw [← e]
  have : Finite (Fix (D.sums.bar ∘ s)) := (inferInstance : Finite (Fix (bar ∘ s)))
  have he := D.sums.symmetric ho (D.equivariant hc h) hc
  change _ = _ + Nat.card (Fix (bar ∘ s)) + _ at he
  exact_mod_cast he

theorem trace (hp : 8100 < p) (hr : regular p a b) (hb : Odd b)
    (d : PolarizedData p a b) (hc : Function.Commute s bar) (h : D.Compatible s F)
    (e₁ : Nat.card (Fix F) = Nat.card (Coker (1-d.f)))
    (e₂ : Nat.card (Fix (-F)) = Nat.card (Coker (1+d.f)))
    [Finite (Fix s)] [Finite (Fix (bar ∘ s))] [Finite (Fix (s ∘ s))]
    (ht : Nat.card (Fix s) + Nat.card (Fix (bar ∘ s)) = 2*(p+1)) :
    counts p a b (Nat.card (Fix s)) (Nat.card (Fix (s ∘ s))) := by
  obtain ⟨ha,hb'⟩ := signs_card hp hr d.characteristic
  rw [← e₁] at ha
  rw [← e₂] at hb'
  have hinv : Function.Involutive bar := D.sums.invol
  have he : bar ∘ (bar ∘ s) = s := by ext x; exact hinv _
  have hs : (bar ∘ s) ∘ (bar ∘ s) = s ∘ s := by
    ext x
    simp only [Function.comp_apply,hc (s x),hinv (s (s x))]
  have hc' : Function.Commute (bar ∘ s) bar := fun x => congrArg bar (hc x)
  have : Finite (Fix (bar ∘ (bar ∘ s))) := by rw [he]; infer_instance
  have : Finite (Fix ((bar ∘ s) ∘ (bar ∘ s))) := by rw [hs]; infer_instance
  have hh := D.formula hp hb hc' (D.twist h) hb'
  rw [hs,he] at hh
  exact solve_counts ht (D.formula hp hb hc h ha) hh

#print axioms trace
end Divisor
end CDHDLog.HyperII.Theta
