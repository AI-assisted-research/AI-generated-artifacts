import WireFamily

/-! Average-case transfer from an all-input net on the descriptions
above threshold. No restriction is imposed on the description law.
This uses the stronger common-tape conclusion of §6.1. -/
noncomputable section
namespace CDHDLog.Circuits.Compiler
open scoped Classical
open Finset

def AllGood (F : Levels) : Prop :=
  ∀ (A : Family), plain A → ∀ k : ℕ → ℕ, poly k → (∀ n, 0 < k n) →
    ∃ B : Family, plain B ∧ ∀ n d, 1 / (k n : ℝ) ≤ cdhSuccess (F n) d (A n) →
      ∀ a, logCorrect (F n) d (B n) a

def Converse (F : Levels) : Prop :=
  ∀ (A : Family), plain A → ∃ B : Family, plain B ∧
    ∀ n d, logSuccess (F n) d (A n) ≤ cdhSuccess (F n) d (B n)

theorem mean_le_one {α : Type} [Fintype α] [Nonempty α] {s : α → ℝ} (h : ∀ a, s a ≤ 1) :
    mean s ≤ 1 := by
  rw [mean,div_le_iff₀ (by positivity)]
  simpa using sum_le_sum (s:=univ) (fun a _ => h a)

theorem good_bound (L : Level) (d : L.D) {A B : Net} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : δ ≤ cdhSuccess L d A → ∀ a, logCorrect L d B a) :
    cdhSuccess L d A ≤ δ + logSuccess L d B := by
  have : NeZero (L.p d) := ⟨(L.prime d).ne_zero⟩
  by_cases hs : δ ≤ cdhSuccess L d A
  · have hl : logSuccess L d B = 1 := by
      have hp := (L.prime d).ne_zero
      simp [logSuccess,h hs,mean,ZMod.card,hp]
    rw [hl]
    refine le_trans ?_ (le_add_of_nonneg_left hδ)
    unfold cdhSuccess
    exact mean_le_one fun _ => mean_le_one fun _ => by split <;> norm_num
  have hl : 0 ≤ logSuccess L d B := by
    unfold logSuccess mean
    exact div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (by positivity)
  exact (not_le.mp hs).le.trans (le_add_of_nonneg_right hl)

theorem good_average {L : Level} (μ : Law L) {A B : Net} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ d, δ ≤ cdhSuccess L d A → ∀ a, logCorrect L d B a) :
    ∑ d, μ.mass d * cdhSuccess L d A ≤ δ + ∑ d, μ.mass d * logSuccess L d B := by
  have he := sum_le_sum (s:=univ) (fun d _ =>
    mul_le_mul_of_nonneg_left (good_bound L d hδ (h d)) (μ.nn d))
  simpa only [mul_add,sum_add_distrib,← sum_mul,μ.total,one_mul] using he

variable {F : Levels}

theorem breaks_log (f : AllGood F) (μ : ∀ n, Law (F n)) :
    breaks F μ cdhSuccess → breaks F μ logSuccess := by
  rintro ⟨A,hA,P,hP,ho⟩
  let Q : Polynomial ℕ := P+P
  have hQ (n : ℕ) : 0 < Q.eval n := by
    rw [show Q = P+P by rfl,Polynomial.eval_add]; exact Nat.add_pos_left (hP n) _
  obtain ⟨B,hB,e⟩ := f A hA Q.eval ⟨Q,fun _ => le_rfl⟩ hQ
  refine ⟨B,hB,Q,hQ,?_⟩
  intro N
  obtain ⟨n,hn,hs⟩ := ho N
  refine ⟨n,hn,?_⟩
  have he : 1 / (((P.eval n : ℕ) : ℝ)) = 2 * (1 / (((Q.eval n : ℕ) : ℝ))) := by
    rw [show Q = P+P by rfl,Polynomial.eval_add,Nat.cast_add,← two_mul]
    have := hP n
    field_simp
  have hp := hQ n
  linarith only [hs,he,good_average (μ n) (by positivity) (e n)]

theorem breaks_cdh (r : Converse F) (μ : ∀ n, Law (F n)) :
    breaks F μ logSuccess → breaks F μ cdhSuccess := by
  rintro ⟨A,hA,P,hP,ho⟩
  obtain ⟨B,hB,e⟩ := r A hA
  refine ⟨B,hB,P,hP,?_⟩
  intro N
  obtain ⟨n,hn,hs⟩ := ho N
  exact ⟨n,hn,hs.trans (sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (e n d) ((μ n).nn d))⟩

theorem fixed_group (f : AllGood F) : fixedGroup F := by
  intro g A hA k hk hp
  obtain ⟨B,hB,e⟩ := f A hA k hk hp
  exact ⟨B,hB,fun n => e n (g n)⟩

theorem theorem10_of_nets
    (fw : Forward → ∀ F, Canonical F → AllGood F)
    (rv : ∀ F, Canonical F → Converse F) : Theorem10 := by
  intro hf F h
  exact ⟨fun μ => ⟨breaks_log (fw hf F h) μ,breaks_cdh (rv F h) μ⟩,
    fixed_group (fw hf F h)⟩

#print axioms theorem10_of_nets
end CDHDLog.Circuits.Compiler
