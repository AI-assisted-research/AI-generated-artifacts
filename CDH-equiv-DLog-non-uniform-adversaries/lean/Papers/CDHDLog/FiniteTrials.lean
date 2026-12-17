import Sampling

/-! Transfer from ideal independent trials to capped binary draws. -/
noncomputable section
namespace CDHDLog.Online
open Nonuniform
open scoped Classical
variable {S T K : Type} [Fintype S] [Fintype T] {t : ℕ}

theorem independent_family (f : Fin t → S → ℝ) :
    mean (fun s : Fin t → S => ∏ i, f i (s i)) = ∏ i, mean (f i) := by
  have e := Fintype.prod_sum f
  simp only [mean, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ]
  rw [e]

theorem all_hit (P : Fin t → Prop) :
    (∏ i, hit (P i)) = hit (∀ i, P i) := by
  by_cases h : ∀ i, P i
  · simp [hit, h]
  · rw [show hit (∀ i, P i) = 0 by simp [hit, h]]
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hit, hi])

omit [Fintype S] in
theorem mapM_votes (f : S → Option K) (s : Fin t → S) (y : Fin t → K)
    (h : ∀ i, f (s i) = some (y i)) :
    (List.ofFn s).mapM f = some (List.ofFn y) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.mapM_cons, h 0]
    rw [ih (fun i => s i.succ) (fun i => y i.succ) (fun i => h i.succ)]
    rfl

theorem transfer [Fintype K] (f : S → Option K) (g : T → K) (c : ℝ)
    (h : ∀ y, mean (fun s => hit (f s = some y)) = c * mean (fun u => hit (g u = y)))
    (P : List K → Prop) :
    c^t * mean (fun u : Fin t → T => hit (P (List.ofFn (g ∘ u)))) ≤
      mean (fun s : Fin t → S => hit (∃ l, (List.ofFn s).mapM f = some l ∧ P l)) := by
  let val (y : Fin t → K) := hit (P (List.ofFn y))
  let w (y : Fin t → K) (s : Fin t → S) := val y * hit (∀ i, f (s i) = some (y i))
  let v (y : Fin t → K) (u : Fin t → T) := val y * hit (∀ i, g (u i) = y i)
  have he (y : Fin t → K) : c^t * mean (v y) = mean (w y) := by
    unfold v w
    rw [mean_mul, mean_mul]
    simp_rw [← all_hit]
    rw [independent_family (fun i s => hit (f s = some (y i))),
      independent_family (fun i u => hit (g u = y i))]
    simp_rw [h]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hv (u : Fin t → T) : hit (P (List.ofFn (g ∘ u))) = ∑ y, v y u := by
    rw [Finset.sum_eq_single (g ∘ u)]
    · simp [v, val, hit]
    · intro y _ hy
      have hn : ¬ ∀ i, g (u i) = y i := fun e => hy (funext e).symm
      simp [v, hit, hn]
    · simp
  have hw (s : Fin t → S) : (∑ y, w y s) ≤ hit (∃ l, (List.ofFn s).mapM f = some l ∧ P l) := by
    by_cases hsome : ∃ y : Fin t → K, ∀ i, f (s i) = some (y i)
    · obtain ⟨y,hy⟩ := hsome
      rw [Finset.sum_eq_single y]
      · simp only [w, hy, hit, implies_true, ite_true, mul_one]
        exact hit_mono fun hp => ⟨_, mapM_votes f s y hy, hp⟩
      · intro z _ hzy
        have hn : ¬ ∀ i, f (s i) = some (z i) := fun e =>
          hzy (funext fun i => Option.some.inj ((e i).symm.trans (hy i)))
        simp [w, hit, hn]
      · simp
    · rw [Finset.sum_eq_zero (fun y _ => show w y s = 0 by
        have hn : ¬ ∀ i, f (s i) = some (y i) := fun e => hsome ⟨y,e⟩
        simp [w, hit, hn])]
      exact (hit_bounds _).1
  simp_rw [hv]
  rw [mean_sum (fun u y => v y u), Finset.mul_sum]
  simp_rw [he]
  rw [← mean_sum (fun s y => w y s)]
  exact mean_mono hw

theorem cap (t : ℕ) {η : ℝ} (hη : 0 < η) :
    3 * t * (1 / (2 : ℝ)^attempts t η) ≤ η/2 := by
  by_cases ht : t = 0
  · simp [ht]; positivity
  have hl : Real.log (6 * t / η) ≤ Real.log ((2 : ℝ)^attempts t η) := by
    rw [Real.log_pow]
    exact (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mp (Nat.le_ceil _)
  have he := (Real.log_le_log_iff (by positivity) (by positivity)).mp hl
  field_simp at he ⊢
  linarith

theorem accept_bound {p : ℕ} (hp : 1 < p) (t : ℕ) {η : ℝ} (hη : 0 < η) :
    1 - η / 2 ≤ accept3 p (attempts t η) ^ t := by
  let r := attempts t η
  let d := 1 / (2 : ℝ)^r
  have hd : d ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) |>.trans (by norm_num)
  have hd' : 0 ≤ 1 - d := sub_nonneg.mpr hd
  have h₁ : 1 - d ≤ pass (p-1) r := pass_lower (by omega)
  have h₂ : 1 - d ≤ pass p r := pass_lower (by omega)
  have h₃ : (1 - d)^3 ≤ accept3 p r := by
    rw [pow_succ, sq, mul_assoc]
    exact mul_le_mul h₁ (mul_self_le_mul_self hd' h₂) (mul_self_nonneg _) (hd'.trans h₁)
  calc
    _ ≤ 1 + ((3*t : ℕ) : ℝ) * (-d) := by
      have := cap t hη
      change 3 * t * d ≤ η/2 at this
      push_cast
      linarith
    _ ≤ (1 + -d) ^ (3*t) := one_add_mul_le_pow (by linarith) _
    _ ≤ _ := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg hd' _) h₃ _

theorem complement (U : Type) [Fintype U] [Nonempty U] (P : U → Prop) :
    mean (fun u => hit (P u)) = 1 - mean (fun u => hit (¬ P u)) := by
  rw [← mean_const (X := U) 1, ← mean_sub]
  apply congrArg mean
  funext u
  by_cases h : P u <;> simp [hit, h]

/-- Lemma 9 probability bound including fresh solver coins and all
rejection failures. There is no assumption of uniform accepted draws. -/
theorem accuracy : Accuracy := by
  intro p hp Coins _ _ A δ η hδ hη hη' hA x
  by_cases hs : (p : ℝ) - 1 < 2 / δ
  · simp only [solves, small_order_correct A x δ _ hs, hit, ite_true, mean_const]
    linarith
  let t := trials p δ η
  let r := attempts t η
  let g (s : Coins × Seed (ZMod p)) := candidate (A s.1) x s.2
  have he : mean (fun s : Fin t → Coins × Seed (ZMod p) =>
      hit (plurality (List.ofFn (g ∘ s)) ≠ target x)) ≤ η / 2 := by
    have hc := cdh_trials A x δ η hδ hη (by
      rw [Fintype.card_units, ZMod.card, Nat.cast_sub hp.out.one_le, Nat.cast_one]
      exact le_of_not_gt hs) hA
    rw [ZMod.card] at hc
    convert hc using 2
    rfl
  have hgood : 1 - η / 2 ≤ mean (fun s : Fin t → Coins × Seed (ZMod p) =>
      hit (plurality (List.ofFn (g ∘ s)) = target x)) := by
    rw [complement]
    exact sub_le_sub_left he _
  have hv (y : ZMod p) : mean (fun s : Tape p r Coins => hit (vote A x s = some y)) =
      accept3 p r * mean (fun s => hit (g s = y)) := by
    simpa only [Option.some.injEq, g] using
      vote_mean (r := r) A x (fun z => hit (z = some y)) (by simp [hit])
  calc
    _ ≤ (1 - η/2) * (1 - η/2) := by nlinarith [sq_nonneg η]
    _ ≤ _ := (mul_le_mul (accept_bound hp.out.one_lt t hη) hgood
       (by linarith) (by linarith [accept_bound hp.out.one_lt t hη])).trans
       ((transfer (vote A x) g (accept3 p r) hv (fun l => plurality l = target x)).trans
        (mean_mono (fun s => hit_mono (by
          rintro ⟨l, hl, hy⟩
          simp [answer, hs, hl, hy]))))

#print axioms accuracy
end CDHDLog.Online
