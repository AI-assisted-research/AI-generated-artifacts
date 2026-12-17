import CompareList
import HiddenProjection

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5.2. Equality of explicit and hidden reduced classes by their five
coefficients. The projection target survives every comparison.
-/
noncomputable section
namespace CDHDLog.Machine.Public.Hidden
open Bits Bits.Regs CantorCode Polynomial
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {f : Pol p}

def fields (y : Reduced f) :=
  [y.u.coeff 0,y.u.coeff 1,y.u.coeff 2,y.v.coeff 0,y.v.coeff 1]

def headFields (a : Fin 4 → ZMod p) (x : Reduced (quintic a)) :=
  [a 0,a 1,a 2,a 3] ++ fields x

omit [Fact p.Prime] in
private theorem eq_of_coeff {u v : Pol p} {n : ℕ} (hu : u.natDegree < n)
    (hv : v.natDegree < n) (h : ∀ i < n, u.coeff i = v.coeff i) : u = v := by
  ext i
  by_cases hi : i < n
  · exact h i hi
  rw [coeff_eq_zero_of_natDegree_lt (by omega : u.natDegree < i),
    coeff_eq_zero_of_natDegree_lt (by omega : v.natDegree < i)]

private theorem short (x : Reduced f) : x.v.natDegree < 2 := by
  by_cases hz : x.v = 0
  · simp [hz]
  have hl := x.lower
  rw [degree_eq_natDegree hz,degree_eq_natDegree x.monic.ne_zero] at hl
  exact (WithBot.coe_lt_coe.mp hl).trans_le x.small

theorem fields_injective : Function.Injective (fields (f := f)) := by
  intro x y he
  simp only [fields,List.cons.injEq] at he
  have hu : x.u = y.u := by
    apply eq_of_coeff (Nat.lt_succ_of_le x.small) (Nat.lt_succ_of_le y.small)
    intro i hi
    interval_cases i <;> tauto
  have hv : x.v = y.v := by
    apply eq_of_coeff (short x) (short y)
    intro i hi
    interval_cases i <;> tauto
  cases x; cases y; cases hu; cases hv; rfl

variable (P : Presentation p) (a : Fin 4 → ZMod p)
    (x y z : Reduced (quintic a)) (r : File) (ys : List P.G)

theorem pack_parts : List.ofFn (pack a x y) = headFields a x ++ fields y := by
  simp only [List.ofFn_succ,List.ofFn_zero]
  rfl

theorem handles_eq : handles P (pack a x y) =
    P.g :: ((headFields a x).map P.label ++ (fields y).map P.label) := by
  have hh := congrArg (List.map P.label) (pack_parts a x y)
  rw [List.map_append,List.map_ofFn] at hh
  exact congrArg (List.cons P.g) hh

def compare := Labels.compareList 9 5

theorem compare_class (hp : 2 < p) :
    Framed P compare
      ⟨atRest ((fields z).map Explicit.word ++ r),handles P (pack a x y),ys⟩
      ⟨Labels.rest r (decide (z=y)),handles P (pack a x y),ys⟩ (2400*weight p) 0 := by
  apply Framed.of_effect
  intro tail
  let s := (headFields a x).map P.label ++ ((fields y).map P.label ++ tail)
  have hlo : ((headFields a x).map P.label).length = 9 := by simp [headFields,fields]
  have hh : ∀ j (hj : j < (fields y).length), s[9+j]? = some (P.label (fields y)[j]) := by
    intro j hj
    unfold s
    rw [List.getElem?_append_right (by omega),hlo,Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simpa using hj),List.getElem?_map,List.getElem?_eq_getElem hj]
    rfl
  have he := Labels.compare_list P s ys r hp 9 (fields z) (fields y) rfl (by simp [fields]) hh
  have hf : decide (fields z = fields y) = decide (z=y) := by
    simp [fields_injective.eq_iff]
  rw [hf] at he
  simp only [Frame.extend,handles_eq,List.cons_append,List.append_assoc]
  exact he

#print axioms compare_class
end CDHDLog.Machine.Public.Hidden
