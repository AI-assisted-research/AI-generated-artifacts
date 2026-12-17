import ThetaSemilinear

/-! Descent of the coordinate functions by a linear change over the residue field. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

open Polynomial

theorem scalar_adjust {K : Type} [Field K] [IsAlgClosed K] {n : ℕ} (hn : 1 < n) {k : K}
    (hk : k ≠ 0) : ∃ t : K, t ≠ 0 ∧ t*k = t^n := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq k (show 0 < n-1 by omega)
  refine ⟨t,fun he => hk (by rw [← ht,he,zero_pow (by omega : n-1 ≠ 0)]),?_⟩
  rw [← ht,← pow_succ',Nat.sub_add_cancel (by omega)]

theorem add_adjust {K : Type} [Field K] [IsAlgClosed K] {n : ℕ} (hn : 1 < n) (k : K) :
    ∃ t : K, k+t = t^n := by
  have hp := FiniteField.X_pow_card_sub_X_natDegree_eq K hn
  have hd : (X^n-X-C k).natDegree = n := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C,hp]; omega),hp]
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root (X^n-X-C k) (fun h => by
    have hu := natDegree_eq_of_degree_eq_some (n:=0) h
    omega)
  simp only [IsRoot,eval_sub,eval_pow,eval_X,eval_C] at ht
  exact ⟨t,by linear_combination -ht⟩

theorem abscissa_data : ∃ d : Res v, d ≠ 0 ∧ ∃ e : Res v, ∀ x, D.Affine x →
    d * D.param (frob c x) + e = (d * D.param x + e) ^ p := by
  let : CharP (Res v) p := D.charP
  let : IsAlgClosed (Res v) := closed_residue _
  obtain ⟨u,b,hu,h⟩ := D.param_f
  obtain ⟨d,hd,he⟩ := scalar_adjust (Fact.out : p.Prime).one_lt hu
  obtain ⟨e,he'⟩ := add_adjust (Fact.out : p.Prime).one_lt (d*b)
  refine ⟨d,hd,e,fun x hx => ?_⟩
  rw [h x hx,mul_add,← mul_assoc,he,add_assoc,he',add_pow_char,mul_pow]

theorem ordinate_data : ∃ d : Res v, d ≠ 0 ∧ ∀ x, d * D.ordY (frob c x) = (d * D.ordY x) ^ p := by
  let : IsAlgClosed (Res v) := closed_residue _
  obtain ⟨c,hc,h⟩ := D.ordY_f
  obtain ⟨d,hd,he⟩ := scalar_adjust (Fact.out : p.Prime).one_lt hc
  exact ⟨d,hd,fun x => by rw [h,← mul_assoc,he,mul_pow]⟩

def dil := D.abscissa_data.choose
def offset := D.abscissa_data.choose_spec.2.choose
def stretch := D.ordinate_data.choose
def abscissa (x : Plane) := D.dil * D.param x + D.offset
def ordinate (x : Plane) := D.stretch * D.ordY x

@[simp] theorem dil_ne : D.dil ≠ 0 := D.abscissa_data.choose_spec.1
@[simp] theorem stretch_ne : D.stretch ≠ 0 := D.ordinate_data.choose_spec.1
theorem abscissa_f {x : Plane} (hx : D.Affine x) :
    D.abscissa (frob c x) = D.abscissa x ^ p := D.abscissa_data.choose_spec.2.choose_spec x hx
@[simp] theorem ordinate_f (x : Plane) : D.ordinate (frob c x) = D.ordinate x ^ p :=
  D.ordinate_data.choose_spec.2 x
@[simp] theorem ordinate_neg (x : Plane) : D.ordinate (-x) = -D.ordinate x := by simp [ordinate]

theorem abscissa_onto (u : Res v) : ∃ x, D.Affine x ∧ D.abscissa x = u := by
  obtain ⟨x,hx,he⟩ := D.param_onto ((u-D.offset)/D.dil)
  exact ⟨x,hx,by rw [abscissa,he,mul_div_cancel₀ _ D.dil_ne,sub_add_cancel]⟩

#print axioms abscissa_f
#print axioms ordinate_f

end Normalized
end CDHDLog.HyperII.Series
