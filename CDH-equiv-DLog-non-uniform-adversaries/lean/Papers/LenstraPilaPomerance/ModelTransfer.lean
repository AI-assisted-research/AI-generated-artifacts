import PointChange

/-! The two point counts of a hyperelliptic model suffice. The odd
trace supplies a rational Weierstrass point in the sextic case.
See HyperII.pdf, Lenstra, Pila and Pomerance (20010214), §§2–3. -/
noncomputable section
namespace CDHDLog.HyperII
open Polynomial PointCount

def CurveModel (p : ℕ) [Fact p.Prime] (a b : ℤ) : Prop :=
  ∃ (D : ZMod p) (_ : Fact (¬ IsSquare D)) (f : Pol p),
    (f.natDegree = 5 ∨ f.natDegree = 6) ∧ Squarefree f ∧
      counts p a b (projective f) (projective (extend D f))

def ModelRealization : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 8100 < p → ∀ a b : ℤ, regular p a b → Odd b → CurveModel p a b

variable {p : ℕ} [Fact p.Prime]

theorem odd_model (hp : 2 < p) (f : Pol p) (hf : f.natDegree = 5 ∨ f.natDegree = 6)
    (hs : Squarefree f) (ho : Odd (projective f)) :
    ∃ g : Pol p, g.natDegree = 5 ∧ Squarefree g ∧
      ∀ (K : Type) [Field K] [Fintype K] (i : ZMod p →+* K),
        Nat.card (Points (g.map i))+1 = projective (f.map i) := by
  rcases hf with h|h
  · exact ⟨f,h,hs,fun _ _ _ i => quintic_count i h⟩
  obtain ⟨a,ha⟩ := branch hp h ho
  let g := f.comp (X+C a)
  have he : g.natDegree = 6 := by simp [g,natDegree_comp,h]
  have hg : g.eval 0 = 0 := by simp [g,eval_comp,ha]
  have hsq : Squarefree g := (Change.translate a (show g = _ by rfl)).squarefree hs
  obtain ⟨h₁,h₂⟩ := quintic_of_zero hg hsq he
  exact ⟨g.reverse,h₁,h₂,fun _ _ _ i => (reverse_count i he hg).trans (shift_count i h a)⟩

theorem points_of_models (r : ModelRealization) : PointRealization := by
  intro p inst hp a b hr hb
  obtain ⟨D,hD,f,hf,hs,hc⟩ := r p hp a b hr hb
  have ho : Odd (projective f) := by
    have hipp := inst.out.odd_of_ne_two (by omega)
    rw [← Int.odd_coe_nat,hc.1]
    obtain ⟨i,hi⟩ := (Int.odd_coe_nat _).mpr hipp
    obtain ⟨j,hj⟩ := hr.1
    exact ⟨i-j,by omega⟩
  obtain ⟨g,hg,hg',he⟩ := odd_model (by omega) f hf hs ho
  let : Fintype (Ext D) := Fintype.ofEquiv _ (QuadraticAlgebra.equivProd D 0).symm
  have h₁ := he (ZMod p) (RingHom.id _)
  rw [map_id,map_id] at h₁
  refine ⟨D,hD,g,hg,hg',?_⟩
  rw [h₁,extend,he (Ext D) (base D)]
  exact hc

theorem theorem1_of_models (r : ModelRealization) : Theorem1 :=
  theorem1_of_pointcounts (points_of_models r)

#print axioms points_of_models
#print axioms theorem1_of_models
end CDHDLog.HyperII
