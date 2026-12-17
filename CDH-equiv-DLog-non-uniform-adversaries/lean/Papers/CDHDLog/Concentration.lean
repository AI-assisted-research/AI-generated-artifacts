import Amplification

/-! Independent votes in Lemma 9 (PDF pp. 9–10). -/
noncomputable section
namespace CDHDLog.Online
open Nonuniform
open scoped Classical

variable {S K : Type} [Fintype S] [Nonempty S]

omit [Nonempty S] in
theorem independent_product (f : S → ℝ) (t : ℕ) :
    mean (fun s : Fin t → S => ∏ i, f (s i)) = mean f ^ t := by
  have e := Fintype.prod_sum (κ := fun _ : Fin t => S) (fun _ x => f x)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  simp only [mean, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, div_pow]
  rw [e]

def score (y z w : K) : ℝ :=
  1 - (1/4) * hit (w = y) + (1/3) * hit (w = z)

theorem score_nn (y z w : K) : 0 ≤ score y z w := by
  unfold score
  linarith [(hit_bounds (w = y)).2, (hit_bounds (w = z)).1]

theorem score_prod (y z : K) (l : List K) (hne : z ≠ y) :
    (l.map (score y z)).prod * (4/3 : ℝ) ^ votes y l = (4/3 : ℝ) ^ votes z l := by
  induction l with
  | nil => simp [votes]
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, votes, pow_add]
    rw [← ih]
    by_cases h : a = y
    · have h' : a ≠ z := fun e => hne (e.symm.trans h)
      simp only [score, hit, ite_eq_left h, ite_eq_right h', pow_zero, pow_one]
      ring
    · by_cases h' : a = z
      · simp only [score, hit, ite_eq_right h, ite_eq_left h', pow_zero, pow_one]
        ring
      · simp only [score, hit, ite_eq_right h, ite_eq_right h', pow_zero]
        ring

/-- Below 2/3 the per-rival estimate suffices. Above it, disjointness
of two distinct answers improves the bound. -/
theorem score_bound (f : S → K) (y z : K) (hne : z ≠ y) (δ : ℝ)
    (hδ : 0 < δ)
    (hc : δ ≤ mean (fun s => hit (f s = y)))
    (hw : mean (fun s => hit (f s = z)) ≤ δ / 2) :
    mean (fun s => score y z (f s)) ≤ 1 - δ ^ 2 / 8 := by
  have hd : mean (fun s => hit (f s = y)) + mean (fun s => hit (f s = z)) ≤ 1 := by
    rw [← mean_add, ← mean_const (X := S) 1]
    apply mean_mono
    intro s
    by_cases h : f s = y
    · simp [hit, h, Ne.symm hne]
    · simpa [hit, h] using (hit_bounds (f s = z)).2
  have hu : δ ≤ 1 := by
    refine hc.trans ?_
    rw [← mean_const (X := S) 1]
    exact mean_mono fun s => (hit_bounds _).2
  unfold score
  rw [mean_add, mean_sub, mean_const, mean_mul, mean_mul]
  by_cases h : δ ≤ 2/3
  · nlinarith
  · nlinarith

theorem bad_vote (f : S → K) (y z : K) (hne : z ≠ y) (δ : ℝ)
    (hδ : 0 < δ) (hc : δ ≤ mean (fun s => hit (f s = y)))
    (hw : mean (fun s => hit (f s = z)) ≤ δ / 2) (t : ℕ) :
    mean (fun s : Fin t → S =>
      hit (votes y (List.ofFn (f ∘ s)) ≤ votes z (List.ofFn (f ∘ s)))) ≤
        Real.exp (-(t : ℝ) * δ ^ 2 / 8) := by
  calc
    _ ≤ mean (fun s : Fin t → S => ∏ i, score y z (f (s i))) := by
      apply mean_mono
      intro s
      unfold hit
      split
      · rename_i h
        have hle := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4/3) h
        have he := score_prod y z (List.ofFn (f ∘ s)) hne
        rw [← he] at hle
        have ha : 1 ≤ ((List.ofFn (f ∘ s)).map (score y z)).prod := by
          apply le_of_mul_le_mul_right _ (by positivity : 0 < (4/3 : ℝ)^votes y (List.ofFn (f ∘ s)))
          rwa [one_mul]
        simpa [List.map_ofFn, List.prod_ofFn, Function.comp_def] using ha
      · exact Finset.prod_nonneg fun i _ => score_nn _ _ _
    _ = mean (fun s => score y z (f s)) ^ t := independent_product (fun s => score y z (f s)) t
    _ ≤ (Real.exp (-(δ^2) / 8)) ^ t := by
      have h := score_bound f y z hne δ hδ hc hw
      apply pow_le_pow_left₀
      · rw [← mean_const (X := S) 0]
        exact mean_mono fun s => score_nn _ _ _
      · linarith [Real.add_one_le_exp (-(δ^2) / 8)]
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- Union bound for plurality with the manuscript's exact trial count. -/
theorem ideal_trials [Fintype K] [Zero K] [Nontrivial K] (f : S → K) (y : K) (δ η : ℝ)
    (hδ : 0 < δ) (hη : 0 < η) (hc : δ ≤ mean (fun s => hit (f s = y)))
    (hw : ∀ z, z ≠ y → mean (fun s => hit (f s = z)) ≤ δ / 2) :
    mean (fun s : Fin (trials (Fintype.card K) δ η) → S =>
      hit (plurality (List.ofFn (f ∘ s)) ≠ y)) ≤ η / 2 := by
  let t := trials (Fintype.card K) δ η
  let loss (s : Fin t → S) (z : K) :=
    hit (z ≠ y ∧ votes y (List.ofFn (f ∘ s)) ≤ votes z (List.ofFn (f ∘ s)))
  let e := Real.exp (-(t : ℝ) * δ ^ 2 / 8)
  have hl (z : K) : mean (fun s => loss s z) ≤ e := by
    by_cases h : z = y
    · simp [h, loss, hit, mean_const, e]
      positivity
    · exact le_trans (mean_mono (fun _ => hit_mono And.right)) (bad_vote f y z h δ hδ hc (hw z h) t)
  calc
    _ ≤ mean (fun s => ∑ z, loss s z) := by
      apply mean_mono
      intro s
      have hnn (z : K) (_ : z ∈ Finset.univ) : 0 ≤ loss s z := (hit_bounds _).1
      by_cases h : plurality (List.ofFn (f ∘ s)) = y
      · simpa [h, hit] using Finset.sum_nonneg hnn
      have hn := mt (wins (List.ofFn (f ∘ s)) y) h
      push Not at hn
      obtain ⟨z,hz,hv⟩ := hn
      refine le_trans ?_ (Finset.single_le_sum hnn (Finset.mem_univ z))
      simp [loss, hit, hz, hv, h]
    _ ≤ ∑ _ : K, e := by
      rw [mean_sum loss]
      exact Finset.sum_le_sum fun z _ => hl z
    _ = Fintype.card K * e := by simp
    _ ≤ η / 2 := by
      have hk : (0 : ℝ) < Fintype.card K := by positivity
      have ht : 8 * (δ ^ 2)⁻¹ * Real.log (2 * Fintype.card K / η) ≤ (t : ℝ) := Nat.le_ceil _
      have hlog : Real.log (2 * Fintype.card K / η) ≤ (t : ℝ) * δ^2 / 8 := by
        have h := mul_le_mul_of_nonneg_right ht (sq_nonneg δ)
        field_simp at h
        linarith
      have he : e ≤ (2 * (Fintype.card K : ℝ) / η)⁻¹ := by
        rw [← Real.exp_log (by positivity : 0 < 2 * (Fintype.card K : ℝ) / η), ← Real.exp_neg]
        exact Real.exp_le_exp.mpr (by linarith)
      refine (mul_le_mul_of_nonneg_left he hk.le).trans ?_
      field_simp
      exact le_rfl

#print axioms ideal_trials

theorem cdh_trials [Field K] [Fintype K] (A : S → Solver K) (x : Pair K) (δ η : ℝ)
    (hδ : 0 < δ) (hη : 0 < η) (hsize : 2 / δ ≤ (Fintype.card Kˣ : ℝ))
    (hA : δ ≤ mean (fun c => success (A c))) :
    mean (fun s : Fin (trials (Fintype.card K) δ η) → S × Seed K =>
      hit (plurality (List.ofFn (fun j => candidate (A (s j).1) x (s j).2)) ≠ target x))
      ≤ η / 2 := by
  apply ideal_trials (fun s : S × Seed K => candidate (A s.1) x s.2) (target x) δ η hδ hη
  · rw [mean_prod, fresh_correct]
    exact hA
  · intro z hz
    rw [mean_prod]
    refine (fresh_wrong A x z hz).trans ?_
    have h := (div_le_iff₀ hδ).mp hsize
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

#print axioms cdh_trials
end CDHDLog.Online
