import ThetaPairs

/-! Replace the exceptional fiber over zero in the symmetric square.
This counts points fixed by either sign of Frobenius without a trace
formula or a torsion-module comparison for the curve itself. -/
noncomputable section
namespace CDHDLog.HyperII.Theta
open scoped Classical
open Finset
variable {C A : Type} [AddCommGroup A]

namespace SumMap
variable (D : SumMap C A) {s : C → C} {F : A →+ A}

def Equivariant (s : C → C) (F : A →+ A) :=
  ∀ x y, D.add (s x) (s y) = F (D.add x y)

def toFixed (h : D.Equivariant s F) (q : Pair s) : Fix F :=
  ⟨D.add q.val.1 q.val.2.1,by
    rcases q with ⟨⟨x,y,b⟩,hq⟩
    change F (D.add x y) = D.add x y
    rw [← h]
    cases b
    · rw [hq.1,hq.2]
    · rw [hq.1,hq.2,D.comm]⟩

def sameFiber (h : D.Equivariant s F) (g : Fix F) :
    {q // D.toFixed h q = g} ≃ D.Fiber s g.val :=
  Equiv.subtypeEquivRight fun _ => Subtype.ext_iff

theorem not_negative (ho : Odd (Nat.card (Fix F))) (g : Fix F) (hg : g.val ≠ 0) :
    g.val ≠ -g.val := by
  let H : AddSubgroup A :=
    { carrier := {x | F x=x}, zero_mem' := map_zero F
      add_mem' := fun {x y} hx hy => (map_add F x y).trans (congrArg₂ (· + ·) hx hy)
      neg_mem' := fun {x} hx => (map_neg F x).trans (congrArg Neg.neg hx) }
  let x : H := ⟨g.val,g.property⟩
  have he := addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard x)
  obtain ⟨k,hk⟩ : Odd (Nat.card H) := ho
  intro hn
  have hz : (2:ℕ) • x = 0 := by
    rw [two_nsmul]
    exact Subtype.ext (eq_neg_iff_add_eq_zero.mp hn)
  rw [hk,mul_comm 2,add_smul,mul_smul,hz,smul_zero,zero_add,one_smul] at he
  exact hg (congrArg Subtype.val he)

theorem nonzero_card (ho : Odd (Nat.card (Fix F))) (h : D.Equivariant s F) (g : Fix F) (hg : g.val ≠ 0) :
    Nat.card {q // D.toFixed h q = g} = 2 := by
  obtain ⟨x,y,e⟩ := D.onto g.val hg
  rw [Nat.card_congr (D.sameFiber h g)]
  have hn := not_negative ho g hg
  exact D.fiber_two s hn x y e (D.unique (s x) (s y) x y
    (by rw [h,e,g.property]; exact hn) (by rw [h,e,g.property]))

theorem symmetric (ho : Odd (Nat.card (Fix F))) (h : D.Equivariant s F) (hc : Function.Commute s D.bar)
    [Finite (Fix F)] [Finite (Fix s)] [Finite (Fix (D.bar ∘ s))] [Finite (Fix (s ∘ s))] :
    Nat.card (Fix s)^2 + Nat.card (Fix (s ∘ s)) + 2 =
      Nat.card (Fix s) + Nat.card (Fix (D.bar ∘ s)) + 2*Nat.card (Fix F) := by
  let z : Fix F := ⟨0,map_zero F⟩
  let : Finite (Pair s) := Finite.of_equiv _ (partition s).symm
  let : Fintype (Fix F) := Fintype.ofFinite _
  let f := fun g : Fix F => Nat.card {q // D.toFixed h q = g}
  have hz : f z = Nat.card (Fix s) + Nat.card (Fix (D.bar ∘ s)) := by
    unfold f
    rw [Nat.card_congr (D.sameFiber h z)]
    change Nat.card (D.Fiber s 0) = _
    rw [Nat.card_congr (D.zeroFiber s hc),Nat.card_sum]
  have he (g : Fix F) : f g + (if g=z then 2 else 0) = 2 +
      if g=z then (Nat.card (Fix s) + Nat.card (Fix (D.bar ∘ s))) else 0 := by
    by_cases hg : g=z
    · simp [hg,hz,add_comm]
    have hn : g.val ≠ 0 := fun h => hg (Subtype.ext h)
    simp [hg,f,D.nonzero_card ho h g hn]
  have ht := sum_congr (rfl : (univ : Finset (Fix F)) = univ) (fun g _ => he g)
  have ha : (∑ g, f g) = Nat.card (Pair s) := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (D.toFixed h)),Nat.card_sigma]
  rw [sum_add_distrib,sum_add_distrib,ha,Nat.card_congr (partition s),
    Nat.card_sum,Nat.card_prod] at ht
  simpa only [sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,smul_eq_mul,
    Nat.card_eq_fintype_card,sq,mul_comm,add_assoc,add_comm,add_left_comm] using ht

#print axioms symmetric
end SumMap
end CDHDLog.HyperII.Theta
