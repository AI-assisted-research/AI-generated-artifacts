import Circuits
import Nonuniform

/-!
CDH–DLog, PDF pp. 9–10. Lemma 9 with independent tapes, including
bounded binary rejection sampling. The solver receives fresh coins, with
invalid results already mapped to the identity (zero in exponent notation).
-/
noncomputable section
namespace CDHDLog.Online
open scoped Classical
open Nonuniform

def trials (p : ℕ) (δ η : ℝ) : ℕ :=
  ⌈8 * (δ ^ 2)⁻¹ * Real.log (2 * p / η)⌉₊

def attempts (t : ℕ) (η : ℝ) : ℕ :=
  ⌈Real.log (6 * t / η) / Real.log 2⌉₊

/-- Each attempt uses exactly ceil(log₂ n) independent bits. -/
abbrev Draw (n r : ℕ) := Fin r → Fin (2 ^ ell n)

def sample {n r : ℕ} (d : Draw n r) : Option ℕ :=
  (List.ofFn (fun j => (d j).val)).find? (fun x => decide (x < n))

abbrev Tape (p r : ℕ) (Coins : Type) :=
  Draw (p-1) r × Draw p r × Draw p r × Coins

variable {p r t : ℕ} [Fact p.Prime] {Coins : Type}

/-- Translate the first draw to the range 1 through p−1. -/
def vote (A : Coins → Solver (ZMod p)) (x : Pair (ZMod p))
    (s : Tape p r Coins) : Option (ZMod p) := do
  let a ← sample s.1
  let c ← sample s.2.1
  let d ← sample s.2.2.1
  let u := ((a+1 : ℕ) : ZMod p)
  if h : u ≠ 0 then
    return candidate (A s.2.2.2) x (Units.mk0 u h, c, d)
  else none

/-- Any exhausted draw counts as failure. -/
def answer (A : Coins → Solver (ZMod p)) (x : Pair (ZMod p)) (δ : ℝ)
    (s : Fin t → Tape p r Coins) : Option (ZMod p) :=
  if (p : ℝ) - 1 < 2 / δ then some (enumeratePair x)
  else ((List.ofFn s).mapM (vote A x)).map plurality

def solves (A : Coins → Solver (ZMod p)) [Fintype Coins] (x : Pair (ZMod p)) (δ η : ℝ) : ℝ :=
  let n := trials p δ η
  mean fun s : Fin n → Tape p (attempts n η) Coins =>
    hit (answer A x δ s = some (target x))

/-- The probability statement includes finite stateless randomized solvers.
Uniform fresh coins and all binary draws are averaged jointly. -/
def Accuracy : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Coins : Type) [Fintype Coins] [Nonempty Coins]
    (A : Coins → Solver (ZMod p)) (δ η : ℝ), 0 < δ → 0 < η → η < 1 →
    δ ≤ mean (fun c => success (A c)) →
    ∀ x, 1 - η ≤ solves A x δ η

/-- Counts of calls, basic binary samples and equality comparisons are
bounded by a polynomial in the three parameters. The enumeration branch
scans all residues, the other branch compares at most t² pairs of votes. -/
def work (p : ℕ) (δ η : ℝ) : ℕ :=
  let n := trials p δ η
  if (p : ℝ) - 1 < 2 / δ then p
  else n + 3*n*attempts n η*ell p + n^2

def Budget : Prop :=
  ∃ P : Polynomial ℕ, ∀ (p : ℕ) [Fact p.Prime] (δ η : ℝ),
    0 < δ → δ ≤ 1 → 0 < η → η < 1 →
    work p δ η ≤ P.eval (ell p + ⌈1 / δ⌉₊ + ⌈Real.log (1 / η)⌉₊)

/-- Does not yet account for bit-level implementation of public field
arithmetic or derive machine running time from the operation counts. -/
def Lemma9 : Prop := Accuracy ∧ Budget

theorem small_order_correct (A : Coins → Solver (ZMod p)) (x : Pair (ZMod p))
    (δ : ℝ) (s : Fin t → Tape p r Coins) (h : (p : ℝ) - 1 < 2 / δ) :
    answer A x δ s = some (target x) := by
  simp [answer, h, enumerate_eq]

#print axioms small_order_correct

/-- The paper's one-trial identity also holds with independent solver coins. -/
theorem fresh_correct {K : Type} [Field K] [Fintype K] [Fintype Coins] (A : Coins → Solver K) (x : Pair K) :
    mean (fun c => mean (fun s => hit (candidate (A c) x s = target x))) =
      mean (fun c => success (A c)) := by
  simp only [correct_probability]

theorem fresh_wrong {K : Type} [Field K] [Fintype K] [Fintype Coins] [Nonempty Coins] (A : Coins → Solver K)
    (x : Pair K) (z : K) (hz : z ≠ target x) :
    mean (fun c => mean (fun s => hit (candidate (A c) x s = z))) ≤
      1 / (Fintype.card Kˣ : ℝ) := by
  rw [← mean_const (X := Coins) (1 / (Fintype.card Kˣ : ℝ))]
  exact mean_mono fun c => wrong_probability (A c) x z hz

/-- At most a 2⁻ʳ fraction of binary tapes fail all r attempts. -/
theorem rejection_count (n r : ℕ) (hn : 0 < n) :
    Fintype.card {s : Draw n r // sample s = none} * 2^r ≤ Fintype.card (Draw n r) := by
  have hlarge (s : {s : Draw n r // sample s = none}) (j : Fin r) :
      n ≤ (s.val j).val := by
    have H := s.property
    simp [sample, List.find?_eq_none] at H
    exact H j
  let f : {s : Draw n r // sample s = none} → (Fin r → Fin (2 ^ ell n - n)) :=
    fun s j => ⟨(s.val j).val - n, by
      have := hlarge s j
      have := (s.val j).isLt
      omega⟩
  have hi : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    funext j
    apply Fin.ext
    have e := congrArg Fin.val (congrFun he j)
    change (x.val j).val - n = (y.val j).val - n at e
    have := hlarge x j
    have := hlarge y j
    omega
  have h := Fintype.card_le_of_injective f hi
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [← mul_pow]
  unfold Draw
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  apply Nat.pow_le_pow_left
  cases he : ell n with
  | zero => simp; omega
  | succ k =>
    have hl := Nat.pow_lt_of_lt_clog (b := 2) (x := n) (y := k)
      (by change k < ell n; omega)
    rw [pow_succ]
    omega

#print axioms fresh_correct
#print axioms fresh_wrong
#print axioms rejection_count
end CDHDLog.Online
