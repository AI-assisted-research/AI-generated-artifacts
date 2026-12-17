import Derivatives

/-! Existence of a Stepanov polynomial by a coefficient count. -/
noncomputable section
namespace CDHDLog.Stepanov
open Polynomial Finset
open scoped Classical
variable {p I J s : ℕ} [Fact p.Prime] {f : Pol p}

abbrev Equations (I J s d : ℕ) := (r : Fin s) × Fin (I+J+d*r.val)

theorem equation_count (I J s d : ℕ) :
    2 * Fintype.card (Equations I J s d) = 2*s*(I+J)+d*(s*(s-1)) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) s, ← sum_range_id_mul_two]
  push_cast
  ring

def columns (f : Pol p) (v : ZMod p) (s : ℕ) (u : Bool × Idx I J)
    (k : Equations I J s f.natDegree) : ZMod p :=
  if u.1 then (row f I v k.1.val u.2).coeff k.2.val else
    (row f 0 1 k.1.val u.2).coeff k.2.val

theorem constraints (f : Pol p) (v : ZMod p)
    (h : Fintype.card (Equations I J s f.natDegree) < 2*(I*J)) :
    ∃ a b : Idx I J → ZMod p, (∃ t, a t ≠ 0 ∨ b t ≠ 0) ∧ ∀ r < s,
      (∑ t, a t • row f 0 1 r t) + (∑ t, b t • row f I v r t) = 0 := by
  have hn : ¬ LinearIndependent (ZMod p) (columns (I := I) (J := J) f v s) := by
    intro hi
    have he := hi.fintype_card_le_finrank
    rw [Module.finrank_pi] at he
    exact h.not_ge (by simpa [Idx] using he)
  obtain ⟨g,hg,u,hu⟩ := Fintype.not_linearIndependent_iff.mp hn
  refine ⟨fun t => g (false,t), fun t => g (true,t), ?_, ?_⟩
  · rcases u with ⟨_|_, t⟩
    · exact ⟨t,Or.inl hu⟩
    · exact ⟨t,Or.inr hu⟩
  intro r hr
  ext n
  rw [coeff_zero,coeff_add,finsetSum_coeff,finsetSum_coeff]
  by_cases hlt : n < I+J+f.natDegree*r
  · let k : Equations I J s f.natDegree := ⟨⟨r,hr⟩,⟨n,hlt⟩⟩
    have hsum := congrFun hg k
    rw [Fintype.sum_prod_type, Fintype.sum_bool] at hsum
    simpa [Pi.zero_apply,Finset.sum_apply,Pi.smul_apply,columns,k,coeff_smul,add_comm]
      using hsum
  · have hc (z : ℕ) (w : ZMod p) (t : Idx I J) :
        (row f z w r t).coeff n = 0 :=
      coeff_eq_zero_of_natDegree_lt ((row_bound f z w r t).trans_le (le_of_not_gt hlt))
    simp [coeff_smul,hc]

theorem block_bound (a : Idx I J → ZMod p) :
    (block a).natDegree ≤ I + (J-1)*p := by
  apply natDegree_sum_le_of_forall_le
  intro t _
  apply le_trans (natDegree_C_mul_le _ _)
  apply le_trans natDegree_mul_le
  rw [natDegree_X_pow, ← pow_mul, natDegree_X_pow]
  exact Nat.add_le_add t.1.isLt.le (Nat.mul_le_mul_right p (by omega))

theorem auxiliary (v : ZMod p) (hf : Squarefree f) (hd : 1 ≤ f.natDegree)
    (hi : 2*I ≤ p) (hs : s < p)
    (hc : Fintype.card (Equations I J s f.natDegree) < 2*(I*J)) :
    ∃ g : Pol p, g ≠ 0 ∧ g.natDegree ≤ I + (J-1)*p + f.natDegree*I ∧
      ∀ x : ZMod p, f.eval x ≠ 0 → f.eval x ^ I = v → s ≤ g.rootMultiplicity x := by
  obtain ⟨a,b,hn,he⟩ := constraints f v hc
  have hne := auxiliary_ne_zero hf hd hi a b hn
  refine ⟨_,hne,?_,?_⟩
  · apply natDegree_add_le_of_degree_le
    · exact (block_bound _).trans (Nat.le_add_right _ _)
    · apply le_trans natDegree_mul_le
      rw [natDegree_pow,mul_comm I]
      exact Nat.add_le_add_right (block_bound _) _
  intro x hx hv
  apply multiplicity f hs _ hne x hx
  intro r hr
  have hleft := D_eval f 0 r a x
  rw [pow_zero,mul_one,pow_zero] at hleft
  rw [D_add, eval_add, hleft, D_eval, hv, ← eval_add, he r hr, eval_zero]

theorem count_values (v : ZMod p) (hf : Squarefree f) (hd : 1 ≤ f.natDegree)
    (hi : 2*I ≤ p) (hs : s < p)
    (hc : Fintype.card (Equations I J s f.natDegree) < 2*(I*J))
    (V : Finset (ZMod p)) (hV : ∀ x ∈ V, f.eval x ≠ 0 ∧ f.eval x ^ I = v) :
    V.card * s ≤ I + (J-1)*p + f.natDegree*I := by
  obtain ⟨g,hg,hdeg,hm⟩ := auxiliary v hf hd hi hs hc
  calc
    _ = ∑ _x ∈ V, s := by simp
    _ ≤ ∑ x ∈ V, g.roots.count x := sum_le_sum fun x hx => by
      rw [count_roots]
      exact hm x (hV x hx).1 (hV x hx).2
    _ ≤ ∑ x : ZMod p, g.roots.count x := sum_le_sum_of_subset_of_nonneg
      (subset_univ V) (fun _ _ _ => Nat.zero_le _)
    _ = g.roots.card := Multiset.sum_count_eq_card (fun _ _ => mem_univ _)
    _ ≤ _ := (card_roots' _).trans hdeg

#print axioms count_values
end CDHDLog.Stepanov
