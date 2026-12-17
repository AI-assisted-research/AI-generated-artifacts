import PairCoordinates
import Projection

/-! Separate the neutral element, rational affine points and the
quadratic part of the reduced pair count. -/
noncomputable section
namespace CDHDLog.PointCount
open Polynomial
variable {p : ℕ} [Fact p.Prime] (f : Pol p)

abbrev Points {K : Type} [Field K] (g : K[X]) :=
  {z : K × K // z.2^2 = g.eval z.1}

abbrev QuadPairs (t : ZMod p) :=
  {z : ZMod p × ZMod p × ZMod p // quad z.1 t ∣ f - lin z.2.1 z.2.2 ^ 2}

abbrev Charts := Unit ⊕ Points f ⊕ (Σ t, QuadPairs f t)

def build : Charts f → Reduced f
  | .inl _ => Divisor.neutral f
  | .inr (.inl P) => affine f _ _ P.property
  | .inr (.inr ⟨t,⟨⟨a,c,d⟩,h⟩⟩) =>
    ⟨quad a t,lin c d,quad_monic _ _,(quad_degree ..).le,
      (lin_degree ..).trans_lt (by rw [degree_eq_natDegree (quad_monic ..).ne_zero,quad_degree]; norm_num),h⟩

theorem build_injective (hp : 2 < p) : Function.Injective (build f) := by
  rintro (⟨⟩|⟨⟨x,y⟩,h⟩|⟨t,⟨⟨a,c,d⟩,h⟩⟩) (⟨⟩|⟨⟨x',y'⟩,h'⟩|⟨t',⟨⟨a',c',d'⟩,h'⟩⟩) he <;>
    have hu := congrArg Reduced.u he <;> have hv := congrArg Reduced.v he <;>
    have hd := congrArg natDegree hu <;>
    simp only [build,Divisor.neutral,affine,natDegree_one,natDegree_X_sub_C,quad_degree] at hu hv hd <;>
    try omega
  · rfl
  · have hx := C_injective (sub_right_inj.mp hu)
    have hy := C_injective hv
    subst x'; subst y'; rfl
  · obtain ⟨ha,ht⟩ := quad_inj hp hu
    obtain ⟨hc,hd⟩ := lin_inj hv
    subst a'; subst t'; subst c'; subst d'; rfl

theorem ext_pair {a b : Reduced f} (hu : a.u = b.u) (hv : a.v = b.v) :
    a = b := by cases a; cases b; cases hu; cases hv; rfl

theorem build_surjective (hp : 2 < p) : Function.Surjective (build f) := by
  intro b
  have hd := b.lower
  rw [degree_eq_natDegree b.monic.ne_zero] at hd
  have hs := b.small
  interval_cases h : b.u.natDegree
  · have hu := eq_one_of_monic_natDegree_zero b.monic h
    have hv : b.v = 0 := by
      by_contra hn
      rw [degree_eq_natDegree hn] at hd
      exact (Nat.not_lt_zero _) (WithBot.coe_lt_coe.mp hd)
    exact ⟨.inl (),ext_pair f hu.symm hv.symm⟩
  · obtain ⟨x,hx⟩ := monic_one_form b.monic h
    have hz : b.v.natDegree = 0 := by
      by_cases hv : b.v = 0
      · simp [hv]
      rw [degree_eq_natDegree hv] at hd
      have hlt : b.v.natDegree < 1 := WithBot.coe_lt_coe.mp hd
      omega
    obtain ⟨y,hy⟩ := natDegree_eq_zero.mp hz
    have he := b.divisor
    rw [hx,← hy,dvd_iff_isRoot,IsRoot,eval_sub,eval_pow,eval_C,sub_eq_zero] at he
    exact ⟨.inr (.inl ⟨(x,y),he.symm⟩),ext_pair f hx.symm hy⟩
  · obtain ⟨a,t,ha⟩ := monic_two hp b.monic h
    have h₁ : b.v.degree ≤ 1 := by
      by_cases hv : b.v = 0
      · simp [hv]
      rw [degree_eq_natDegree hv] at hd
      rw [degree_eq_natDegree hv]
      have hlt : b.v.natDegree < 2 := WithBot.coe_lt_coe.mp hd
      exact WithBot.coe_le_coe.mpr (show b.v.natDegree ≤ 1 by omega)
    have hv := lin_form b.v h₁
    have he := b.divisor
    rw [ha,hv] at he
    exact ⟨.inr (.inr ⟨t,⟨(a,b.v.coeff 0,b.v.coeff 1),he⟩⟩),ext_pair f ha.symm hv.symm⟩

theorem card_reduced (hp : 2 < p) :
    Nat.card (Reduced f) = 1 + (Nat.card (Points f) + ∑ t, Nat.card (QuadPairs f t)) := by
  rw [← Nat.card_congr (Equiv.ofBijective (build f) ⟨build_injective f hp,build_surjective f hp⟩)]
  unfold Charts
  rw [Nat.card_sum,Nat.card_sum,Nat.card_sigma]
  simp

#print axioms card_reduced
end CDHDLog.PointCount
