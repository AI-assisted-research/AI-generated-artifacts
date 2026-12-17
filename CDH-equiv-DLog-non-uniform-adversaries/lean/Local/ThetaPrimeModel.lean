import ThetaQuintic
import ThetaDescent

/-! A separable quintic over the prime field and its geometric points. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

open Polynomial

def embed : ZMod p →+* Res v := by
  let : CharP (Res v) p := D.charP
  exact ZMod.castHom (dvd_refl p) _

theorem over_prime_field : ∃ f : Pol p, f.map D.embed = D.equation := by
  let : CharP (Res v) p := D.charP
  change D.equation ∈ Polynomial.lifts D.embed
  rw [lifts_iff_coeff_lifts]
  intro i
  apply (Theta.fixed_field D.embed _).mp
  rw [ZMod.card,← frobenius_def,← coeff_map,D.equation_f]

def model : Pol p := D.over_prime_field.choose
theorem map_model : D.model.map D.embed = D.equation := D.over_prime_field.choose_spec
theorem model_degree : D.model.natDegree = 5 := by
  rw [← natDegree_map D.embed,D.map_model,D.equation_degree]
theorem model_squarefree : Squarefree D.model := by
  apply Separable.squarefree
  rw [← separable_map D.embed,D.map_model]
  exact D.equation_separable

abbrev Curve := Theta.Chart D.equation

def reflect (z : D.Curve) : D.Curve :=
  ⟨(z.val.1,-z.val.2),by rw [neg_sq]; exact z.property⟩

def fr (z : D.Curve) : D.Curve :=
  ⟨(z.val.1.map (· ^ p),z.val.2 ^ p),by
    let : CharP (Res v) p := D.charP
    have he := Theta.section_map (frobenius (Res v) p) D.equation z.val.1
    rw [D.equation_f] at he
    change (frobenius (Res v) p z.val.2)^2 =
      Theta.sectionValue D.equation (z.val.1.map (frobenius (Res v) p)) / 1
    rw [← _root_.map_pow,z.property,_root_.map_div₀,map_one,he]⟩

theorem reflect_twice : Function.Involutive D.reflect := by
  intro z
  exact Subtype.ext (Prod.ext rfl (neg_neg z.val.2))

theorem fr_commute : Function.Commute D.fr D.reflect := by
  let : CharP (Res v) p := D.charP
  intro z
  exact Subtype.ext (Prod.ext rfl (map_neg (frobenius (Res v) p) z.val.2))

theorem at_infinity : D.equation.coeff 6 = 0 := coeff_eq_zero_of_natDegree_lt
  (by rw [D.equation_degree]; decide)

def infinity : D.Curve := ⟨(none,0),by simp [Theta.sectionValue,D.at_infinity]⟩
def pointOf (x : Plane) (hx : D.Affine x) : D.Curve :=
  ⟨(some (D.abscissa x),D.ordinate x),by simpa [Theta.sectionValue] using D.equation_value hx⟩

#print axioms model_squarefree
#print axioms pointOf

end Normalized
end CDHDLog.HyperII.Series
