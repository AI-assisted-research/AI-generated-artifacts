import ThetaTrace

/-! The two charts of the degree-two projection, allowing a quadratic twist.
The point at infinity of the base has fiber y² = coefficient of X⁶. -/
noncomputable section
namespace CDHDLog.HyperII.Theta
open Polynomial PointCount Finset
open scoped Classical
variable {K L : Type} [Field K] [Field L]

def sectionValue (f : K[X]) : Option K → K
  | none => f.coeff 6
  | some x => f.eval x

theorem section_map (i : K →+* L) (f : K[X]) (x : Option K) :
    sectionValue (f.map i) (x.map i) = i (sectionValue f x) := by
  cases x <;> simp [sectionValue,coeff_map,eval_map_apply]

abbrev Chart (f : K[X]) (c : K := 1) :=
  {z : Option K × K // z.2^2 = sectionValue f z.1 / c}

def split (f : K[X]) : Chart f ≃ Points f ⊕ Roots (f.coeff 6) where
  toFun
  | ⟨(none,y),h⟩ => .inr ⟨y,by simpa [sectionValue] using h⟩
  | ⟨(some x,y),h⟩ => .inl ⟨(x,y),by simpa [sectionValue] using h⟩
  invFun
  | .inl ⟨(x,y),h⟩ => ⟨(some x,y),by simpa [sectionValue] using h⟩
  | .inr ⟨y,h⟩ => ⟨(none,y),by simpa [sectionValue] using h⟩
  left_inv := by rintro ⟨⟨(_|x),y⟩,h⟩ <;> rfl
  right_inv := by rintro (⟨⟨x,y⟩,h⟩|⟨y,h⟩) <;> rfl

theorem card_chart [Finite K] (f : K[X]) : Nat.card (Chart f) = projective f := by
  rw [Nat.card_congr (split f),Nat.card_sum]
  rfl

def fibers (f : K[X]) (c : K) :
    Chart f c ≃ Σ x : Option K, Roots (sectionValue f x / c) where
  toFun z := ⟨z.val.1,z.val.2,z.property⟩
  invFun z := ⟨(z.1,z.2.val),z.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem twist_sum {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {D : ZMod p} (hD : ¬IsSquare D) (f : Pol p) :
    Nat.card (Chart f) + Nat.card (Chart f D) = 2*(p+1) := by
  rw [Nat.card_congr (fibers f 1),Nat.card_congr (fibers f D),
    Nat.card_sigma,Nat.card_sigma,← sum_add_distrib]
  simp only [div_one,roots_sum hp hD,sum_const,card_univ,Fintype.card_option,ZMod.card,smul_eq_mul,mul_comm]

theorem fixed_field [Fintype K] (i : K →+* L) (x : L) :
    x ^ Fintype.card K = x ↔ ∃ z, i z = x := by
  let q := Fintype.card K
  have hn := FiniteField.X_pow_card_sub_X_ne_zero L (show 1 < q from Fintype.one_lt_card)
  have he : (X^q-X : K[X]).roots.card = (X^q-X : K[X]).natDegree := by
    rw [FiniteField.X_pow_card_sub_X_natDegree_eq K (show 1 < q from Fintype.one_lt_card),
      FiniteField.roots_X_pow_card_sub_X]
    exact card_univ
  have hm := roots_map_of_injective_of_card_eq_natDegree i.injective he
  rw [Polynomial.map_sub,Polynomial.map_pow,map_X,FiniteField.roots_X_pow_card_sub_X] at hm
  have hx := mem_roots hn (a := x)
  rw [← hm] at hx
  simpa [Multiset.mem_map,IsRoot,sub_eq_zero,q] using hx.symm

#print axioms fixed_field
end CDHDLog.HyperII.Theta
