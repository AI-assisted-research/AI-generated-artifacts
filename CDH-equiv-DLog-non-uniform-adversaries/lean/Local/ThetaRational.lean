import ThetaEmbedding

/-! Descent for the three counts, adapting the prime, twist and quadratic charts of ThetaFrobenius. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

open Polynomial PointCount

def rational : Theta.Chart D.model ≃ Theta.Fix D.fr :=
  Theta.descend D.embed D.map_model (d:=1) (e:=1) one_ne_zero (by simp) (by simp)
    D.fr (by intro z; rw [one_mul,ZMod.card]; rfl)

theorem twist_root {q : ZMod p} (hq : ¬ IsSquare q) :
    ∃ t : Res v, t ≠ 0 ∧ t^2 = D.embed q ∧ t^Fintype.card (ZMod p) = -t := by
  let : IsAlgClosed (Res v) := closed_residue _
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (D.embed q) (by decide : 0 < 2)
  have he : (t^Fintype.card (ZMod p))^2 = t^2 := by
    rw [pow_right_comm,ht]
    exact (Theta.fixed_field D.embed _).mpr ⟨q,rfl⟩
  have hn := (_root_.map_ne_zero D.embed).mpr (nonsquare_ne hq)
  refine ⟨t,fun h => hn (by rw [← ht,h]; simp),ht,
    (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left ?_⟩
  intro h
  obtain ⟨y,hy⟩ := (Theta.fixed_field D.embed _).mp h
  rw [← hy,← _root_.map_pow] at ht
  exact hq (by rw [← D.embed.injective ht]; exact IsSquare.sq _)

def twisted {q : ZMod p} (hq : ¬ IsSquare q) :
    Theta.Chart D.model q ≃ Theta.Fix (D.reflect ∘ D.fr) :=
  let ht := (D.twist_root hq).choose_spec
  Theta.descend D.embed D.map_model ht.1 ht.2.1 (e:=-1) (by rw [ht.2.2]; ring)
    (D.reflect ∘ D.fr) (by intro z; rw [neg_one_mul,ZMod.card]; rfl)

def quadratic (q : ZMod p) [Fact (¬ IsSquare q)] :
    Theta.Chart (extend q D.model) ≃ Theta.Fix (D.fr ∘ D.fr) := by
  let : CharP (Res v) p := D.charP
  let : Algebra (ZMod p) (Res v) := ZMod.algebra _ p
  let : IsAlgClosed (Res v) := closed_residue _
  let : Fintype (Ext q) := Fintype.ofEquiv _ (QuadraticAlgebra.equivProd q 0).symm
  have hcard : Fintype.card (Ext q) = p*p := by
    rw [Fintype.card_congr (QuadraticAlgebra.equivProd q 0),Fintype.card_prod,ZMod.card]
  let i := (IsAlgClosed.lift (R:=ZMod p) (S:=Ext q) (M:=Res v)).toRingHom
  have he : (extend q D.model).map i = D.equation := by
    rw [extend,map_map,RingHom.ext_zmod (i.comp (base q)) D.embed,D.map_model]
  refine Theta.descend i he (d:=1) (e:=1) one_ne_zero (by simp) (by simp) _ ?_
  intro z
  rw [hcard,one_mul,pow_mul]
  change ((z.val.1.map (· ^ p)).map (· ^ p),_) = _
  rw [Option.map_map]
  exact Prod.ext (congrArg (fun f => z.val.1.map f) (funext fun x => (pow_mul x p p).symm)) rfl

#print axioms quadratic
#print axioms twisted

end Normalized
end CDHDLog.HyperII.Series
