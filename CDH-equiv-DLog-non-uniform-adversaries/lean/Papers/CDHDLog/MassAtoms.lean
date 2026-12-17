import MassProducts

/-! Section 3.2, p. 5. A pairing of complementary factors suffices
in place of Stirling's formula. -/
noncomputable section
namespace CDHDLog.LocalMass
open Finset Real

theorem factorial_bound (n : ℕ) :
    (n.factorial : ℝ) ≤ (((n : ℝ)+1) / 2)^n := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  have he : (n.factorial : ℝ) = ∏ i ∈ range n, ((i : ℝ) + 1) := by
    rw [← prod_range_add_one_eq_factorial, Nat.cast_prod]
    simp
  have heu : ((((n : ℝ)+1) / 2)^n)^2 = ∏ _i ∈ range n, (((n : ℝ)+1) / 2)^2 := by
    rw [prod_const,card_range,← pow_mul,← pow_mul,mul_comm n]
  rw [heu,he,sq]
  conv_lhs => rhs; rw [← prod_range_reflect (fun i => (i : ℝ) + 1)]
  rw [← prod_mul_distrib]
  apply Finset.prod_le_prod₀ (by intros; positivity)
  intro i hi
  have hi' := mem_range.mp hi
  have heq : (i : ℝ) + (↑(n - 1 - i) : ℝ) + 1 = n := by
    exact_mod_cast (show i + (n - 1 - i) + 1 = n by omega)
  rw [← heq]
  nlinarith [sq_nonneg ((i : ℝ) - ↑(n - 1 - i))]

def atom (w : ℝ → ℝ) (L : ℝ) (S : Finset ℕ) :=
  ((k L).factorial : ℝ) * ∏ q ∈ S, (weight w (Y L) q / Z w (Y L))

variable {L : ℝ} {w : ℝ → ℝ} {S : Finset ℕ} {q : ℕ}

theorem atom_nonneg (hw : Density w) (hz : 0 < Z w (Y L)) :
    0 ≤ atom w L S := by
  apply mul_nonneg (by positivity)
  apply Finset.prod_nonneg
  intro q hq
  unfold weight
  split_ifs with hp
  · have hl := log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast hp.one_le)
    have hv := hw.nonneg (offset (Y L) q)
    positivity
  · simp

theorem supported.mul_bound (hw : Density w) (hz : 0 < Z w (Y L)) (h : supported L q) :
    0 ≤ (weight w (Y L) q / Z w (Y L)) * q ∧
    (weight w (Y L) q / Z w (Y L)) * q ≤ (log (Y L) + 4) / (6 * Z w (Y L)) := by
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr h.1.pos
  have hl := log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast h.1.one_le)
  unfold weight
  rw [ite_eq_left h.1]
  constructor
  · have := hw.nonneg (offset (Y L) q)
    positivity
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_left (hw.bound (offset (Y L) q)) hl, h.logbounds.2]

theorem Regular.one_factor (r : Regular L) (hz : 99/100 ≤ Z w (Y L)) :
    ((k L : ℝ)+1) / 2 * ((log (Y L) + 4) / (6 * Z w (Y L))) ≤
      exp (log (Y L) / 4 - 1/4) := by
  have hz' : 0 < Z w (Y L) := by linarith
  calc
    _ ≤ L / 8 * (3/4) := by
      have hk : 400 ≤ (k L : ℝ) := by linarith [r.lower,r.large]
      have hky : 392 * (k L : ℝ) ≤ L := by
        nlinarith [mul_le_mul_of_nonneg_left r.logYlo r.kpos.le,r.exact]
      have hy : 400 * log (Y L) ≤ L := by
        nlinarith [mul_le_mul_of_nonneg_right hk (show 0 ≤ log (Y L) by linarith [r.logYlo]),r.exact]
      field_simp
      nlinarith [r.exact, mul_le_mul_of_nonneg_left hz r.pos.le]
    _ ≤ exp (log (Y L) / 4) * exp (-1/4) := by
      exact mul_le_mul r.exp_lower (by linarith [add_one_le_exp (-(1:ℝ)/4)])
        (by norm_num) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

theorem atom_bound (r : Regular L) (hw : Density w) (hz : 99/100 ≤ Z w (Y L))
    (h : Local L S) :
    atom w L S ≤ 2 * exp (-3 * L / 4 - k L / 4) := by
  have hz' : 0 < Z w (Y L) := by linarith
  have hh := fun q hq => (h.supp q hq).mul_bound hw hz'
  have hu : atom w L S * product S ≤ exp (L / 4 - k L / 4) := by
    unfold atom product
    rw [Nat.cast_prod,mul_assoc,← prod_mul_distrib]
    calc
      _ ≤ (((k L : ℝ)+1)/2)^(k L) *
          ∏ _q ∈ S, ((log (Y L) + 4) / (6 * Z w (Y L))) :=
        mul_le_mul (factorial_bound _)
          (prod_le_prod₀ (fun q hq => (hh q hq).1) (fun q hq => (hh q hq).2))
          (prod_nonneg fun q hq => (hh q hq).1) (by positivity)
      _ ≤ exp (log (Y L) / 4 - 1/4) ^ (k L) := by
        rw [prod_const,h.size,← mul_pow]
        have := r.logYlo
        apply pow_le_pow_left₀ _ (r.one_factor hz)
        positivity
      _ = _ := by
        rw [← exp_nat_mul]
        congr 1
        linarith [r.exact]
  apply (mul_le_mul_iff_left₀ (show 0 < exp L / 2 by positivity)).mp
  refine (mul_le_mul_of_nonneg_left (h.lower r) (atom_nonneg hw hz')).trans (hu.trans ?_)
  rw [show L / 4 - (k L : ℝ) / 4 = (-3 * L / 4 - k L / 4) + L by ring, exp_add]
  exact le_of_eq (by ring)

#print axioms atom_bound
end CDHDLog.LocalMass
