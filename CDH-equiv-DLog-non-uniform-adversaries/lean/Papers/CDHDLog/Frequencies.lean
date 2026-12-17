import Deletion

/-! Section 3.2, p. 4. Pointwise bounds at both low and high frequencies.
Use the deletion recurrence in place of Cauchy's coefficient estimate. -/
noncomputable section
namespace CDHDLog.LocalMass
open Finset Real

variable {v : ℕ → ℂ} {S : Finset ℕ} {A : ℝ}

theorem E_le_one (hv : ∑ q ∈ S, ‖v q‖ ≤ 1) (n : ℕ) : ‖E v S n‖ ≤ 1 := by
  induction n generalizing S with
  | zero => simp [E_zero]
  | succ n ih =>
    rw [E_succ]
    refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans hv)
    intro q hq
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (ih
      ((sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (by intros; positivity)).trans hv))

theorem E_error {n : ℕ} {D : ℝ} (hp : 0 ≤ A) (hd : 0 ≤ D)
    (hv : ∑ q ∈ S, ‖v q‖ ≤ 1) (ha : ∀ q ∈ S, ‖v q‖ ≤ A)
    (he : ∀ q ∈ S, ‖E v (S.erase q) (n-1)‖ ≤ D) :
    ‖(∑ q ∈ S, v q) * E v S n - E v S (n+1)‖ ≤ n * A * D := by
  · rw [E_succ,sum_mul,← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ j ∈ S, ‖v j‖ * (n * A * D) := by
        apply sum_le_sum
        intro j hj
        rw [← mul_sub,E_erase v hj,norm_mul,norm_mul,norm_mul,Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul_of_nonneg_left (ha j hj) (by positivity))
            (he j hj) (norm_nonneg _) (by positivity)) (norm_nonneg _)
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_of_le_one_left (by positivity) hv

theorem E_collision (hp : 0 ≤ A) (hv : ∑ q ∈ S, ‖v q‖ ≤ 1) (ha : ∀ q ∈ S, ‖v q‖ ≤ A)
    (n : ℕ) : ‖(∑ q ∈ S, v q)^n - E v S n‖ ≤ n * (n-1:ℝ) * A / 2 := by
  induction n with
  | zero => simp [E_zero]
  | succ n ih =>
    rw [pow_succ']
    refine (norm_sub_le_norm_sub_add_norm_sub _ ((∑ q ∈ S, v q) * E v S n) _).trans ?_
    rw [← mul_sub,norm_mul]
    have h := E_error hp (show (0:ℝ) ≤ 1 by norm_num) hv ha
      (n := n) (fun q _ => E_le_one
        ((sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (by intros; positivity)).trans hv) _)
    have h' := (mul_le_of_le_one_left (norm_nonneg ((∑ q ∈ S, v q)^n - E v S n))
      ((norm_sum_le _ _).trans hv)).trans ih
    push_cast
    linarith

theorem E_decay {K : ℕ} {B : ℝ} (hp : 0 ≤ A) (hb : 0 ≤ B)
    (n : ℕ) (hn : n ≤ K) (hv : ∑ q ∈ S, ‖v q‖ ≤ 1) (ha : ∀ q ∈ S, ‖v q‖ ≤ A)
    (hB : ‖∑ q ∈ S, v q‖ + n * A ≤ B) :
    ‖E v S n‖ ≤ (B + √(K * A))^n := by
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    cases n with
    | zero => simp [E_zero]
    | succ n =>
      let R := B + √(K * A)
      have hr : 0 ≤ R := by unfold R; positivity
      have hb' : ‖∑ q ∈ S, v q‖ + n * A ≤ B := by push_cast at hB; linarith
      have hh := ih n (by omega) (by omega) hv ha hb'
      have hEr (q : ℕ) (hq : q ∈ S) : ‖E v (S.erase q) (n-1)‖ ≤ R^(n-1) := by
        apply ih (n-1) (by omega) (by omega)
        · exact (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (by intros; positivity)).trans hv
        · exact fun j hj => ha j (mem_of_mem_erase hj)
        · have hs : ∑ j ∈ S.erase q, v j = (∑ j ∈ S, v j) - v q :=
            eq_sub_of_add_eq (sum_erase_add _ _ hq)
          rw [hs]
          have he := norm_sub_le (∑ j ∈ S, v j) (v q)
          have hna := mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (Nat.sub_le n 1) : ((n-1:ℕ):ℝ) ≤ n) hp
          push_cast at hB
          linarith [ha q hq]
      have h1 := E_error hp (pow_nonneg hr (n-1)) hv ha hEr
      have h2 : (n:ℝ) * A * R^(n-1) ≤ √(K*A) * R^n := by
        cases n with
        | zero => simp; positivity
        | succ m =>
          rw [Nat.succ_sub_one,pow_succ' R m,← mul_assoc]
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr m)
          have hn' := mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (show m+1 ≤ K by omega) : ((m+1:ℕ):ℝ) ≤ K) hp
          unfold R
          nlinarith [Real.sq_sqrt (show 0 ≤ K*A by positivity),
            mul_nonneg hb (Real.sqrt_nonneg (K*A))]
      rw [norm_sub_rev] at h1
      refine (norm_le_norm_sub_add _ ((∑ q ∈ S, v q) * E v S n)).trans ?_
      rw [norm_mul]
      have h3 := mul_le_mul (show ‖∑ q ∈ S, v q‖ ≤ B by
        linarith [show 0 ≤ n*A by positivity]) hh (norm_nonneg _) hb
      refine (add_le_add (h1.trans h2) h3).trans ?_
      unfold R
      rw [pow_succ]
      exact le_of_eq (by ring)

variable {L : ℝ} {w : ℝ → ℝ} (hw : Density w) (hz : 0 < Z w (Y L))

include hw hz

theorem norm_F (t : ℝ) : ‖F w L t‖ ≤ 1 := by
  rw [F_eq_E]
  apply E_le_one
  simp [norm_z hw hz, sum_a hw hz]

theorem collision (t : ℝ) (hp : 0 ≤ A) (ha : ∀ q ∈ primes L, a w L q ≤ A) :
    ‖(phi w (Y L) t)^(k L) - F w L t‖ ≤ k L * (k L - 1:ℝ) * A / 2 := by
  rw [F_eq_E,← sum_z hw]
  apply E_collision hp
  · simp [norm_z hw hz, sum_a hw hz]
  · simpa only [norm_z hw hz] using ha

theorem decay (t : ℝ) (hp : 0 ≤ A) (ha : ∀ q ∈ primes L, a w L q ≤ A) :
    ‖F w L t‖ ≤ (‖phi w (Y L) t‖ + k L * A + √(k L * A))^(k L) := by
  rw [F_eq_E,← sum_z hw]
  apply E_decay hp (by positivity) _ le_rfl _ _ le_rfl
  · simp [norm_z hw hz, sum_a hw hz]
  · simpa only [norm_z hw hz] using ha

#print axioms norm_F
#print axioms collision
#print axioms decay
end CDHDLog.LocalMass
