import CantorLaw

/-! Cantor composition is total on the actual reduced pairs of every
quintic, before assuming existence of any group law. -/
noncomputable section
namespace CDHDLog.Divisor
open Polynomial Machine.CantorCode
variable {p : ℕ} [Fact p.Prime] {f : Pol p}

theorem total (hf : f.natDegree = 5) (a b : Reduced f) : ∃ c, Cantor a b c := by
  let z := prepare a.u a.v b.u b.v
  have hz : z.valid a b := prepare_valid a b
  have hu := U_monic hz
  have hmax : (U z a.u b.u).natDegree ≤ 4 := by
    refine (natDegree_le_of_degree_le ((degree_div_le _ _).trans degree_le_natDegree)).trans ?_
    exact natDegree_mul_le.trans (Nat.add_le_add a.small b.small)
  obtain ⟨c,_,_,hr⟩ := final_pair hf _ _ hu hmax (degree_mod_lt _ hu.ne_zero) (V_correct hz)
  exact ⟨c,z.d,z.r,z.s,z.t,hz.1,hz.2.1,hz.2.2.1,hz.2.2.2.1,hz.2.2.2.2,numerator_dvd hz,hr⟩

theorem finite_pairs (f : Pol p) : Finite (Reduced f) := by
  let E := fun g : Pol p => fun i : Fin 3 => g.coeff i.val
  have hinj (g h : Pol p) (hg : g.natDegree ≤ 2) (hh : h.natDegree ≤ 2)
      (he : E g = E h) : g = h := by
    ext i
    by_cases hi : i < 3
    · exact congrFun he ⟨i,hi⟩
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < i),
        coeff_eq_zero_of_natDegree_lt (by omega : h.natDegree < i)]
  have hs (a : Reduced f) : a.v.natDegree ≤ 2 :=
    (natDegree_le_natDegree a.lower.le).trans a.small
  apply Finite.of_injective (fun a : Reduced f => (E a.u,E a.v))
  intro a b hab
  have hu := hinj a.u b.u a.small b.small (congrArg Prod.fst hab)
  have hv := hinj a.v b.v (hs a) (hs b) (congrArg Prod.snd hab)
  cases a; cases b; cases hu; cases hv; rfl

#print axioms total
#print axioms finite_pairs
end CDHDLog.Divisor
