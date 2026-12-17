import Instantiate

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
pp. 9–10. Conditional transport of the uploaded §6 results to concrete circuits.
The open circuit obligations concern pointwise realizability and size.
No distributional or success hypothesis is part of the transfer interface.
-/
noncomputable section
namespace CDHDLog.Circuits
open scoped Classical
namespace Level
variable {L : Level}

/-- Read an abstract CDH solver at a concrete description. -/
def solver (A : L.abstractLevel.CDH) (d : L.D) : Nonuniform.Solver (ZMod (L.p d)) :=
  A (L.regroup.symm d).1 (L.regroup.symm d).2

def logarithm (B : L.abstractLevel.DL) (d : L.D) : ZMod (L.p d) → ZMod (L.p d) :=
  B (L.regroup.symm d).1 (L.regroup.symm d).2

def law (μ : Law L) : L.abstractLevel.Law where
  mass i := μ.mass (L.regroup i)
  nn i := μ.nn (L.regroup i)
  total := (Equiv.sum_comp L.regroup μ.mass).trans μ.total

theorem cdh_avg (μ : Law L) (A : L.abstractLevel.CDH) :
    Nonuniform.Level.cdhAvg (law μ) A =
      ∑ d, μ.mass d * Nonuniform.success (K := (L.abstractLevel.data (L.regroup.symm d).1).K)
        (A (L.regroup.symm d).1 (L.regroup.symm d).2) := by
  unfold Nonuniform.Level.cdhAvg
  rw [← Equiv.sum_comp L.regroup]
  apply Finset.sum_congr rfl
  intro i _
  generalize he : L.regroup.symm (L.regroup i) = j
  rw [Equiv.symm_apply_apply] at he
  subst j
  rfl

theorem dl_avg (μ : Law L) (B : L.abstractLevel.DL) :
    Nonuniform.Level.dlAvg (law μ) B =
      ∑ d, μ.mass d * Nonuniform.logSuccess (K := (L.abstractLevel.data (L.regroup.symm d).1).K)
        (B (L.regroup.symm d).1 (L.regroup.symm d).2) := by
  unfold Nonuniform.Level.dlAvg
  rw [← Equiv.sum_comp L.regroup]
  apply Finset.sum_congr rfl
  intro i _
  generalize he : L.regroup.symm (L.regroup i) = j
  rw [Equiv.symm_apply_apply] at he
  subst j
  rfl

/-- Import imposes a constraint only when the net returns a valid encoding.
A malformed answer can therefore be normalized to the identity. -/
def readsCDH (C : Net) (A : L.abstractLevel.CDH) : Prop :=
  ∀ d x y z, C.run (L.desc d ++ L.encode d x ++ L.encode d y) = L.encode d z →
    solver A d (x,y) = z

def readsLog (C : Net) (B : L.abstractLevel.DL) : Prop :=
  ∀ d x z, C.run (L.desc d ++ L.encode d x) = L.residue d z → logarithm B d x = z

/-- Export always writes the encoding of the abstract solver output. -/
def writesCDH (A : L.abstractLevel.CDH) (C : Net) : Prop :=
  ∀ d x y, C.run (L.desc d ++ L.encode d x ++ L.encode d y) = L.encode d (solver A d (x,y))

def writesLog (B : L.abstractLevel.DL) (C : Net) : Prop :=
  ∀ d x, C.run (L.desc d ++ L.encode d x) = L.residue d (logarithm B d x)

theorem read_cdh {C : Net} {A : L.abstractLevel.CDH} (h : readsCDH C A) (d : L.D) :
    cdhSuccess L d C ≤ Nonuniform.success (A (L.regroup.symm d).1 (L.regroup.symm d).2) := by
  have : Fact (L.p d).Prime := ⟨L.prime d⟩
  rw [Nonuniform.success, Nonuniform.mean_prod]
  apply Nonuniform.mean_mono
  intro x
  apply Nonuniform.mean_mono
  intro y
  unfold Nonuniform.hit
  split_ifs with h₁ h₂ <;> norm_num
  exact h₂ (h d x y _ h₁)

theorem write_cdh {C : Net} {A : L.abstractLevel.CDH} (h : writesCDH A C) (d : L.D) :
    Nonuniform.success (A (L.regroup.symm d).1 (L.regroup.symm d).2) ≤ cdhSuccess L d C := by
  have : Fact (L.p d).Prime := ⟨L.prime d⟩
  rw [Nonuniform.success, Nonuniform.mean_prod]
  apply Nonuniform.mean_mono
  intro x
  apply Nonuniform.mean_mono
  intro y
  unfold Nonuniform.hit
  split_ifs with h₁ h₂ <;> norm_num
  apply h₂
  revert h₁
  intro e
  exact (h d x y).trans (congrArg (L.encode d) e)

theorem read_log {C : Net} {B : L.abstractLevel.DL} (h : readsLog C B) (d : L.D) :
    logSuccess L d C ≤ Nonuniform.logSuccess (B (L.regroup.symm d).1 (L.regroup.symm d).2) :=
  have : Fact (L.p d).Prime := ⟨L.prime d⟩
  Nonuniform.mean_mono (fun x => Nonuniform.hit_mono (h d x x))

theorem write_log {C : Net} {B : L.abstractLevel.DL} (h : writesLog B C) (d : L.D) :
    Nonuniform.logSuccess (B (L.regroup.symm d).1 (L.regroup.symm d).2) ≤ logSuccess L d C :=
  Nonuniform.mean_mono (fun x => Nonuniform.hit_mono fun e =>
    (h d x).trans (congrArg (L.residue d) e))
end Level
abbrev grouped (F : Levels) := fun n => (F n).abstractLevel

/-- Circuit realization in both directions. Import need only preserve valid
outputs. Export must write valid outputs on every valid input. -/
structure Realization {F : Levels} {R : ∀ n, (grouped F n).Reduction}
    (M : Nonuniform.CircuitModel (grouped F) R) : Prop where
  readCDH : ∀ C, plain C → ∃ A, Nonuniform.SmallCDH M A ∧ ∀ n, Level.readsCDH (C n) (A n)
  readLog : ∀ C, plain C → ∃ B, Nonuniform.SmallDL M B ∧ ∀ n, Level.readsLog (C n) (B n)
  writeCDH : ∀ A, Nonuniform.SmallCDH M A → ∃ C, plain C ∧ ∀ n, Level.writesCDH (A n) (C n)
  writeLog : ∀ B, Nonuniform.SmallDL M B → ∃ C, plain C ∧ ∀ n, Level.writesLog (B n) (C n)

private theorem push {s t : ℕ → ℝ} (h : often s) (h' : ∀ n, s n ≤ t n) :
    Nonuniform.Nonnegligible t := by
  obtain ⟨P,hP,h⟩ := h
  refine ⟨fun n => P.eval n, ⟨P, fun _ => le_rfl⟩, hP, fun N => ?_⟩
  obtain ⟨n,hn,he⟩ := h N
  exact ⟨n,hn,he.trans (h' n)⟩

private theorem pull {s t : ℕ → ℝ} (h : Nonuniform.Nonnegligible s)
    (h' : ∀ n, s n ≤ t n) : often t := by
  obtain ⟨k,⟨P,hP⟩,hpos,h⟩ := h
  refine ⟨P, fun n => (hpos n).trans_le (hP n), fun N => ?_⟩
  obtain ⟨n,hn,he⟩ := h N
  have hn' : 0 < (k n : ℝ) := by exact_mod_cast hpos n
  exact ⟨n,hn,(one_div_le_one_div_of_le hn' (Nat.cast_le.mpr (hP n))).trans (he.trans (h' n))⟩

section
variable {F : Levels} {R : ∀ n, (grouped F n).Reduction}
    (M : Nonuniform.CircuitModel (grouped F) R) (H : Realization M)
include H

/-- Arbitrary description laws, including probability-zero descriptions. -/
theorem transfer_law (μ : ∀ n, Law (F n)) :
    breaks F μ cdhSuccess ↔ breaks F μ logSuccess := by
  have eq := Nonuniform.nonuniform_equivalence M (fun n => Level.law (μ n))
  constructor
  · rintro ⟨C,hC,h⟩
    obtain ⟨A,hA,hread⟩ := H.readCDH C hC
    have hs : Nonuniform.Nonnegligible (fun n => Nonuniform.Level.cdhAvg (Level.law (μ n)) (A n)) := by
      apply push h
      intro n
      rw [Level.cdh_avg]
      exact Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left
        (Level.read_cdh (hread n) d) ((μ n).nn d)
    obtain ⟨B,hB,hb⟩ := eq.mp ⟨A,hA,hs⟩
    obtain ⟨D,hD,hwrite⟩ := H.writeLog B hB
    refine ⟨D,hD,pull hb ?_⟩
    intro n
    rw [Level.dl_avg]
    exact Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left
      (Level.write_log (hwrite n) d) ((μ n).nn d)
  · rintro ⟨C,hC,h⟩
    obtain ⟨B,hB,hread⟩ := H.readLog C hC
    have hs : Nonuniform.Nonnegligible (fun n => Nonuniform.Level.dlAvg (Level.law (μ n)) (B n)) := by
      apply push h
      intro n
      rw [Level.dl_avg]
      exact Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left
        (Level.read_log (hread n) d) ((μ n).nn d)
    obtain ⟨A,hA,ha⟩ := eq.mpr ⟨B,hB,hs⟩
    obtain ⟨D,hD,hwrite⟩ := H.writeCDH A hA
    refine ⟨D,hD,pull ha ?_⟩
    intro n
    rw [Level.cdh_avg]
    exact Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left
      (Level.write_cdh (hwrite n) d) ((μ n).nn d)

theorem transfer_fixed : fixedGroup F := by
  intro g C hC k hk hp
  obtain ⟨A,hA,hread⟩ := H.readCDH C hC
  obtain ⟨B,hB,hs⟩ := Nonuniform.fixed_group M A hA k hk hp (fun n => (F n).regroup.symm (g n))
  obtain ⟨D,hD,hwrite⟩ := H.writeLog B hB
  refine ⟨D,hD,?_⟩
  intro n hg x
  have h := hs n (hg.trans (Level.read_cdh (hread n) (g n))) x
  exact (hwrite n (g n) x).trans (congrArg ((F n).residue (g n)) h)
end

/-- Open compilation obligation for the *actual* clocked machine simulation,
including the three size closures in the supplied CircuitModel. -/
def Realizable : Prop :=
  ∀ F : Levels, Canonical F → ∀ (code : Machine.Program) (T : Polynomial ℕ)
    (R : ∀ n, (grouped F n).Reduction), (∀ n, (R n).bits = (F n).width ∧
      ∀ o σ d A x, (R n).run o σ d A x =
        suppliedRun (semantic o.val ((F n).order_properties o).1) code T σ A x) →
    ∃ M : Nonuniform.CircuitModel (grouped F) R, Realization M

theorem theorem10_of_realizable (hr : Realizable) : Theorem10 := by
  intro hf F hF
  obtain ⟨code,T,h⟩ := instantiate hf
  choose R hR using fun n => h (F n)
  obtain ⟨M,hM⟩ := hr F hF code T R hR
  exact ⟨transfer_law M hM, transfer_fixed M hM⟩

#print axioms transfer_law
#print axioms transfer_fixed
#print axioms theorem10_of_realizable
end CDHDLog.Circuits
