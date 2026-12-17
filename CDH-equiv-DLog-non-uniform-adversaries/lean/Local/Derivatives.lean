import Sparse

/-! The operator f d/dX leaves a factor f^n in place. The second
block of exponents is a polynomial in X^p, so it differentiates to zero. -/
noncomputable section
namespace CDHDLog.Stepanov
open Polynomial Finset
open scoped Classical
variable {p I J : ℕ} [Fact p.Prime] (f : Pol p)

def D (g : Pol p) : Pol p := f * derivative g

def step (n : ℕ) (g : Pol p) : Pol p :=
  f * derivative g + C (n : ZMod p) * (derivative f * g)

theorem step_bound (n i r : ℕ) :
    ((step f n)^[r] (X^i)).natDegree ≤ i + f.natDegree*r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply',step]
    apply natDegree_add_le_of_degree_le
    · refine natDegree_mul_le.trans ?_
      have hd := natDegree_derivative_le ((step f n)^[r] (X^i))
      rw [mul_add,mul_one]
      omega
    · refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
      have hd := natDegree_derivative_le f
      rw [mul_add,mul_one]
      omega

theorem D_step (n : ℕ) (g : Pol p) : D f (g * f^n) = step f n g * f^n := by
  cases n with
  | zero => simp [D,step]
  | succ n =>
    rw [D,derivative_mul,derivative_pow,Nat.add_sub_cancel,step,pow_succ]
    ring

theorem D_factor (g h : Pol p) (hh : derivative h = 0) (r : ℕ) :
    (D f)^[r] (h * g) = h * (D f)^[r] g := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply',D,D,derivative_mul,hh]
    ring

omit [Fact p.Prime] in
theorem D_sum {ι : Type} [Fintype ι] (g : ι → Pol p) (r : ℕ) :
    (D f)^[r] (∑ i, g i) = ∑ i, (D f)^[r] (g i) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [Function.iterate_succ_apply',ih,D,derivative_sum,mul_sum]

def row (n : ℕ) (v : ZMod p) (r : ℕ) (t : Idx I J) : Pol p :=
  C v * ((step f n)^[r] (X ^ t.1.val) * X^t.2.val)

theorem row_bound (n : ℕ) (v : ZMod p) (r : ℕ) (t : Idx I J) :
    (row f n v r t).natDegree < I+J+f.natDegree*r := by
  apply lt_of_le_of_lt (natDegree_C_mul_le _ _)
  apply lt_of_le_of_lt natDegree_mul_le
  rw [natDegree_X_pow]
  have := step_bound f n t.1.val r
  omega

theorem D_eval (n r : ℕ) (a : Idx I J → ZMod p) (x : ZMod p) :
    eval x ((D f)^[r] (block a * f^n)) =
      eval x (∑ t, a t • row f n (f.eval x ^ n) r t) := by
  rw [block,sum_mul,D_sum,eval_finsetSum,eval_finsetSum]
  refine sum_congr rfl fun t _ => ?_
  have h : derivative (C (a t) * (X ^ t.2.val)^p) = 0 := by
    rw [derivative_C_mul,derivative_pow]
    simp
  have ht : (D f)^[r] ((X^t.1.val) * f^n) = (step f n)^[r] (X^t.1.val) * f^n := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply',ih,D_step,Function.iterate_succ_apply']
  rw [show C (a t) * (X ^ t.1.val * (X ^ t.2.val)^p) * f^n =
        C (a t) * (X ^ t.2.val)^p * (X^t.1.val * f^n) by ring, D_factor f _ _ h,ht]
  simp only [smul_eq_C_mul,row,eval_mul,eval_C,eval_pow,eval_X]
  rw [← pow_mul, mul_comm t.2.val, pow_mul, ZMod.pow_card]
  ring

omit [Fact p.Prime] in
theorem D_add (g h : Pol p) (r : ℕ) :
    (D f)^[r] (g+h) = (D f)^[r] g + (D f)^[r] h := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [Function.iterate_succ_apply',ih,D,map_add,mul_add]

/-- At a nonroot of f, if D^r g vanishes for all r<s<p then g has
multiplicity at least s. The strict s<p condition prevents torsion. -/
theorem multiplicity {s : ℕ} (hs : s < p) (g : Pol p) (hg : g ≠ 0)
    (x : ZMod p) (hx : f.eval x ≠ 0)
    (he : ∀ r < s, eval x ((D f)^[r] g) = 0) : s ≤ g.rootMultiplicity x := by
  induction s generalizing g with
  | zero => exact Nat.zero_le _
  | succ s ih =>
    by_contra! h
    have hr : g.IsRoot x := he 0 (by omega)
    have hpos := (rootMultiplicity_pos hg).mpr hr
    obtain ⟨hd,hder⟩ := derivative_drop hg
      (p := p) (a := x) (by rwa [Nat.mod_eq_of_lt (h.trans hs)])
    have hf : f ≠ 0 := by rintro rfl; simp at hx
    have hu := ih (by omega) (D f g) (mul_ne_zero hf hd) (fun r hlt => by
      rw [← Function.iterate_succ_apply]; exact he _ (by omega))
    rw [D,rootMultiplicity_mul (mul_ne_zero hf hd),rootMultiplicity_eq_zero hx,hder] at hu
    omega

end CDHDLog.Stepanov
