import IdealReduce
import QuinticDedekind
import IdealComposition

/-! The reduced pairs are in bijection with Mathlib's ideal class group
of the affine curve. Under this bijection the Cantor relation is precisely
multiplication of ideal classes. -/
noncomputable section
namespace CDHDLog.Divisor
open Polynomial
open scoped nonZeroDivisors
variable {p : ℕ} [Fact p.Prime] {f : Pol p}

def representative [IsDomain (Coord f)] (a : Reduced f) : (Ideal (Coord f))⁰ :=
  ⟨rep a,mem_nonZeroDivisors_iff_ne_zero.mpr (by
    intro he
    have hh : embed f a.u ∈ rep a := first _ _ _
    rw [he,Ideal.zero_eq_bot] at hh
    exact embed_ne a.monic.ne_zero hh)⟩

theorem class_eq_iff [IsDedekindDomain (Coord f)] {I J : (Ideal (Coord f))⁰} :
    ClassGroup.mk0 I = ClassGroup.mk0 J ↔ Same I.val J.val := by
  rw [ClassGroup.mk0_eq_mk0_iff]
  simp only [Same,exists_prop,line]

variable (hp : 2 < p) (hf : f.natDegree = 5) (hs : Squarefree f)

include hp hf hs in
theorem class_bijective :
    let := domain hf
    let := dedekind hp hf hs
    Function.Bijective (fun a : Reduced f => ClassGroup.mk0 (representative a)) := by
  let := domain hf
  let := dedekind hp hf hs
  constructor
  · intro a b h
    apply unique hp hf hs
    exact (class_eq_iff (f := f) (I := representative a) (J := representative b)).mp h
  · intro x
    obtain ⟨I,rfl⟩ := ClassGroup.mk0_surjective (R := Coord f) x
    have hn := mem_nonZeroDivisors_iff_ne_zero.mp I.property
    obtain ⟨a,ha⟩ := reduced_rep hp hf hs hn
    exact ⟨a,(class_eq_iff (f:=f) (I:=representative a) (J:=I)).mpr ha.symm⟩

def classEquiv :
    let := domain hf
    Reduced f ≃ ClassGroup (Coord f) := by
  let := domain hf
  let := dedekind hp hf hs
  exact Equiv.ofBijective _ (class_bijective hp hf hs)

include hp hf hs in
theorem class_cantor (a b c : Reduced f) :
    let := domain hf
    Cantor a b c ↔ classEquiv hp hf hs a * classEquiv hp hf hs b = classEquiv hp hf hs c := by
  let := domain hf
  let := dedekind hp hf hs
  change Cantor a b c ↔ ClassGroup.mk0 (representative a) * ClassGroup.mk0 (representative b) =
    ClassGroup.mk0 (representative c)
  rw [← map_mul,class_eq_iff (f:=f)]
  exact cantor_iff (a:=a) (b:=b) (c:=c) hp hf hs

def classIso (J : Jacobian f) :
    let := domain hf
    let := J.law
    Reduced f ≃+ Additive (ClassGroup (Coord f)) := by
  let := domain hf
  let := J.law
  exact {
    toEquiv := (classEquiv hp hf hs).trans Additive.ofMul
    map_add' := fun a b => ((class_cantor hp hf hs a b (a+b)).mp
      ((J.addition a b (a+b)).mp rfl)).symm }

include hp hf hs in
theorem card_class_group (J : Jacobian f) :
    let := domain hf
    cardJ J = Nat.card (ClassGroup (Coord f)) := by
  let := domain hf
  let := J.finite
  exact Nat.card_eq_fintype_card.symm.trans (Nat.card_congr (classEquiv hp hf hs))

#print axioms classIso
#print axioms card_class_group
end CDHDLog.Divisor
