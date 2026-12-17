import ScalarCode

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5.1. Bounded polynomial families over hidden coefficients. Every fixed
output coefficient can be computed by a finite decision program.
-/
noncomputable section
namespace CDHDLog.Machine
open Polynomial
variable {n : ℕ}

abbrev PolyFamily (n : ℕ) := (s : Input n) → Pol s.p

structure PolyCode (P : PolyFamily n) : Prop where
  bound : ∃ k, ∀ s, (P s).natDegree ≤ k
  coeff : ∀ i, ScalarCode (fun s => (P s).coeff i)

namespace PolyCode
variable {P Q : PolyFamily n}

theorem congr (h : PolyCode P) (he : ∀ s, P s = Q s) : PolyCode Q := funext he ▸ h

theorem const {x : Scalar n} (h : ScalarCode x) : PolyCode (fun s => C (x s)) := by
  refine ⟨⟨0,fun _ => by simp⟩,fun i => ?_⟩
  by_cases hi : i = 0
  · exact h.congr (by intro s; simp [hi])
  · exact ScalarCode.zero.congr (by intro s; simp [coeff_C,hi])

theorem X_code : PolyCode (fun s : Input n => (X : Pol s.p)) := by
  refine ⟨⟨1,fun _ => by simp⟩,fun i => ?_⟩
  by_cases hi : i = 1
  · exact ScalarCode.one.congr (by intro s; simp [hi])
  · exact ScalarCode.zero.congr (by intro s; simp [coeff_X,Ne.symm hi])

theorem zero : PolyCode (fun s : Input n => (0 : Pol s.p)) :=
  (const ScalarCode.zero).congr (by intro s; simp)
theorem one : PolyCode (fun s : Input n => (1 : Pol s.p)) :=
  (const ScalarCode.one).congr (by intro s; simp)

theorem add (h : PolyCode P) (k : PolyCode Q) : PolyCode (fun s => P s + Q s) := by
  obtain ⟨m,hm⟩ := h.bound
  obtain ⟨l,hl⟩ := k.bound
  exact ⟨⟨max m l,fun s => natDegree_add_le _ _ |>.trans (max_le_max (hm s) (hl s))⟩,
    fun i => ((h.coeff i).add (k.coeff i)).congr (by intro s; simp)⟩

theorem sub (h : PolyCode P) (k : PolyCode Q) : PolyCode (fun s => P s - Q s) := by
  obtain ⟨m,hm⟩ := h.bound
  obtain ⟨l,hl⟩ := k.bound
  exact ⟨⟨max m l,fun s => natDegree_sub_le _ _ |>.trans (max_le_max (hm s) (hl s))⟩,
    fun i => ((h.coeff i).sub (k.coeff i)).congr (by intro s; simp)⟩

theorem neg (h : PolyCode P) : PolyCode (fun s => - P s) :=
  (zero.sub h).congr (by intro s; simp)

theorem mul (h : PolyCode P) (k : PolyCode Q) : PolyCode (fun s => P s * Q s) := by
  obtain ⟨m,hm⟩ := h.bound
  obtain ⟨l,hl⟩ := k.bound
  refine ⟨⟨m+l,fun s => natDegree_mul_le.trans (Nat.add_le_add (hm s) (hl s))⟩,fun i => ?_⟩
  simp only [coeff_mul]
  exact ScalarCode.sum (Finset.HasAntidiagonal.antidiagonal i)
    (fun j s => (P s).coeff j.1 * (Q s).coeff j.2)
    (fun j _ => (h.coeff j.1).mul (k.coeff j.2))

theorem pow (h : PolyCode P) (m : ℕ) : PolyCode (fun s => P s ^ m) := by
  induction m with
  | zero => exact one.congr (by intro s; simp)
  | succ m ih => exact (ih.mul h).congr (by intro s; rw [pow_succ])

/-- Split on the actual degree by testing the coefficients from the
highest possible index downwards. Zero has natural degree zero. -/
theorem by_degree (h : PolyCode P) {Y : Scalar n}
    (c : ∀ i, ∃ X : Scalar n, ScalarCode X ∧
      ∀ s, (P s).natDegree = i → X s = Y s) : ScalarCode Y := by
  have chooseDegree (m : ℕ) : ∃ X : Scalar n, ScalarCode X ∧
      ∀ s, (P s).natDegree ≤ m → X s = Y s := by
    induction m with
    | zero =>
      obtain ⟨X,hx,he⟩ := c 0
      exact ⟨X,hx,fun s hs => he s (by omega)⟩
    | succ m ih =>
      obtain ⟨X,hx,he⟩ := ih
      obtain ⟨Z,hz,he'⟩ := c (m+1)
      refine ⟨_,(h.coeff (m+1)).branch ScalarCode.zero hx hz,fun s hs => ?_⟩
      split
      · rename_i h0
        apply he
        by_contra! hgt
        have hdeg : (P s).natDegree = m+1 := by omega
        have hn : P s ≠ 0 := by intro he; simp [he] at hgt
        rw [← hdeg,coeff_natDegree] at h0
        exact leadingCoeff_ne_zero.mpr hn h0
      · rename_i hne
        exact he' s (le_antisymm hs (le_of_not_gt fun hlt =>
          hne (coeff_eq_zero_of_natDegree_lt hlt)))
  obtain ⟨m,hm⟩ := h.bound
  obtain ⟨X,hx,he⟩ := chooseDegree m
  exact hx.congr (fun s => he s (hm s))

theorem lc (h : PolyCode P) : ScalarCode (fun s => (P s).leadingCoeff) :=
  h.by_degree (fun i => ⟨_,h.coeff i,fun s hs => by simp [← hs]⟩)

end PolyCode
end CDHDLog.Machine
