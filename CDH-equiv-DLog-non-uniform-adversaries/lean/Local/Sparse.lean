import Character

/-! Stepanov auxiliary polynomials. A sparse block has I-th derivative
zero. At every geometric root its multiplicity modulo p is therefore
less than I. This proves nonvanishing after adjoining the f^I block. -/
noncomputable section
namespace CDHDLog.Stepanov
open Polynomial Finset
open scoped Classical

variable {p I J : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem derivative_drop {K : Type} [Field K] [CharP K p] {g : K[X]} {a : K}
    (hg : g ≠ 0) (hm : 0 < g.rootMultiplicity a % p) :
    derivative g ≠ 0 ∧
    (derivative g).rootMultiplicity a = g.rootMultiplicity a - 1 := by
  have hr : g.IsRoot a := (rootMultiplicity_pos hg).mp
    (hm.trans_le (Nat.mod_le _ _))
  have hz : (g.rootMultiplicity a : K) ∈ nonZeroDivisors K :=
    mem_nonZeroDivisors_iff_ne_zero.mpr (by
      rw [Ne, CharP.cast_eq_zero_iff K p]
      exact fun he => hm.ne' (Nat.mod_eq_zero_of_dvd he))
  have hd := derivative_rootMultiplicity_of_root_of_mem_nonZeroDivisors hr hz
  refine ⟨?_,hd⟩
  intro he
  have h : 1 < g.rootMultiplicity a := by
    apply lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors hg
    · intro m h
      interval_cases m
      · exact hr
      · simp [he,IsRoot]
    · simp
  rw [he,rootMultiplicity_zero] at hd
  omega

theorem order_residue {K : Type} [Field K] [CharP K p] {g : K[X]} (a : K)
    (hg : g ≠ 0) (h : derivative^[I] g = 0) : g.rootMultiplicity a % p < I := by
  induction I generalizing g with
  | zero => exact (hg h).elim
  | succ i ih =>
    by_contra! hle
    obtain ⟨h₁,h₂⟩ := derivative_drop hg (show 0 < g.rootMultiplicity a % p by omega)
    rw [Function.iterate_succ_apply] at h
    have hu := ih h₁ h
    rw [h₂] at hu
    have hm : (g.rootMultiplicity a - 1) % p = g.rootMultiplicity a % p - 1 := by
      have ht := Nat.mod_add_div (g.rootMultiplicity a) p
      rw [show g.rootMultiplicity a - 1 =
        g.rootMultiplicity a % p - 1 + p * (g.rootMultiplicity a / p) by omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by
          have := Nat.mod_lt (g.rootMultiplicity a) (Fact.out : p.Prime).pos
          omega)]
    omega

abbrev Idx (I J : ℕ) := Fin I × Fin J

def block (a : Idx I J → ZMod p) : Pol p :=
  ∑ t, C (a t) * (X ^ t.1.val * (X ^ t.2.val)^p)

private theorem deriv_const_mul {K : Type} [Field K] (A B : K[X]) (h : derivative B = 0)
    (n : ℕ) : derivative^[n] (A * B) = derivative^[n] A * B := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, derivative_mul, h, mul_zero, add_zero,
      Function.iterate_succ_apply']

theorem deriv_sum {K ι : Type} [Field K] [Fintype ι] (g : ι → K[X]) (n : ℕ) :
    derivative^[n] (∑ i, g i) = ∑ i, derivative^[n] (g i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply',ih, derivative_sum]

theorem block_killed (a : Idx I J → ZMod p) :
    derivative^[I] (block a) = 0 := by
  rw [block, deriv_sum]
  apply sum_eq_zero
  intro t _
  rw [← mul_assoc, deriv_const_mul _ _ (by rw [derivative_pow]; simp)]
  rw [iterate_derivative_eq_zero, zero_mul]
  exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by rw [natDegree_X_pow]; exact t.1.isLt)

theorem block_coeff (hi : I ≤ p) (a : Idx I J → ZMod p) (t : Idx I J) :
    (block a).coeff (t.1.val + t.2.val * p) = a t := by
  rw [block, finsetSum_coeff, sum_eq_single_of_mem t (mem_univ _)]
  · rw [coeff_C_mul, ← pow_mul, ← pow_add, coeff_X_pow, ite_eq_left rfl, mul_one]
  intro s _ hst
  have hn : t.1.val + t.2.val * p ≠ s.1.val + s.2.val * p := by
    intro he
    have hm := congrArg (· % p) he
    simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (t.1.isLt.trans_le hi),
      Nat.mod_eq_of_lt (s.1.isLt.trans_le hi)] at hm
    rw [hm] at he
    exact hst (Prod.ext (Fin.ext hm.symm) (Fin.ext
      (Nat.eq_of_mul_eq_mul_right (Fact.out : p.Prime).pos (Nat.add_left_cancel he).symm)))
  rw [coeff_C_mul, ← pow_mul, ← pow_add, coeff_X_pow, ite_eq_right hn, mul_zero]

theorem order_block {K : Type} [Field K] [CharP K p] [Algebra (ZMod p) K]
    (x : K) (a : Idx I J → ZMod p) (ha : block a ≠ 0) :
    ((block a).map (algebraMap (ZMod p) K)).rootMultiplicity x % p < I := by
  have he (n : ℕ) : derivative^[n] ((block a).map (algebraMap (ZMod p) K)) =
      (derivative^[n] (block a)).map (algebraMap (ZMod p) K) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, derivative_map, Function.iterate_succ_apply']
  exact order_residue (p := p) x (Polynomial.map_ne_zero ha)
    (by rw [he, block_killed, Polynomial.map_zero])

private theorem order_power {K : Type} [Field K] {g : K[X]} {x : K}
    (hg : g ≠ 0) (hx : g.rootMultiplicity x = 1) (n : ℕ) :
    (g^n).rootMultiplicity x = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hg) hg), ih, hx]

/-- At a simple root the two sparse blocks have disjoint possible
multiplicities modulo p. -/
theorem auxiliary_ne_zero {f : Pol p} (hf : Squarefree f) (hd : 1 ≤ f.natDegree)
    (hi : 2*I ≤ p) (a b : Idx I J → ZMod p) (h : ∃ t, a t ≠ 0 ∨ b t ≠ 0) :
    block a + block b * f^I ≠ 0 := by
  intro he
  have heq : block a = -(block b * f^I) := eq_neg_of_add_eq_zero_left he
  have hb : block b ≠ 0 := by
    intro hz
    have ha : block a = 0 := by simp [heq,hz]
    obtain ⟨t,h₁|h₂⟩ := h
    · exact h₁ (by rw [← block_coeff (by omega : I ≤ p) a t,ha,coeff_zero])
    · exact h₂ (by rw [← block_coeff (by omega : I ≤ p) b t,hz,coeff_zero])
  have ha : block a ≠ 0 := heq ▸ neg_ne_zero.mpr (mul_ne_zero hb (pow_ne_zero _ hf.ne_zero))
  let L := AlgebraicClosure (ZMod p)
  let e := algebraMap (ZMod p) L
  have hm : f.map e ≠ 0 := Polynomial.map_ne_zero hf.ne_zero
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (f.map e) (by
    rw [degree_eq_natDegree hm, natDegree_map]
    exact_mod_cast (show f.natDegree ≠ 0 by omega))
  have hone : (f.map e).rootMultiplicity x = 1 := le_antisymm
    (rootMultiplicity_le_one_of_separable (PerfectField.separable_iff_squarefree.mpr hf).map x)
    ((rootMultiplicity_pos hm).mpr hx)
  have hlo := order_block x a ha
  have hhi := order_block x b hb
  have hmap : (block a).map e = (-1) * ((block b).map e * (f.map e)^I) := by
    rw [heq, Polynomial.map_neg, Polynomial.map_mul, Polynomial.map_pow, neg_one_mul]
  change ((block a).map e).rootMultiplicity x % p < I at hlo
  change ((block b).map e).rootMultiplicity x % p < I at hhi
  have hprod := mul_ne_zero (Polynomial.map_ne_zero (f := e) hb) (pow_ne_zero I hm)
  rw [hmap, rootMultiplicity_mul (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) hprod),
    rootMultiplicity_eq_zero (by simp [IsRoot] : ¬ IsRoot (-1 : L[X]) x), zero_add,
    rootMultiplicity_mul hprod, order_power hm hone,
    ← Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega)] at hlo
  omega

#print axioms auxiliary_ne_zero
end CDHDLog.Stepanov
