import Mathlib

/-!
CDH–DLog, PDF pp. 2–5. Statement drafts only. Each named proposition is
a proof obligation. No instance of RH or of the analytic estimates is supplied.
-/
noncomputable section
namespace CDHDLog

open Filter MeasureTheory
open scoped Topology ContDiff

/-- The window, including both endpoints. -/
def interval (x : ℝ) : Set ℝ :=
  Set.Icc (x - x ^ (3 / 4 : ℝ) / 2) (x + x ^ (3 / 4 : ℝ) / 2)

def eligible (b x : ℝ) (m : ℕ) : Prop :=
  (m : ℝ) ∈ interval x ∧ Odd m ∧ Squarefree m ∧
  ∀ q : ℕ, q.Prime → q ∣ m →
    b * Real.log x ^ 4 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (Real.log x / 2) ^ 4

/-- Proposition 2. A finite set of distinct witnesses states the lower bound. -/
def abundance (b : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
    ∃ ms : Finset ℕ, (∀ m ∈ ms, eligible b x m) ∧
      Real.sqrt x * Real.exp (c * Real.log x / Real.log (Real.log x)) ≤ (ms.card : ℝ)

def Proposition2 : Prop := RiemannHypothesis → ∃ b : ℝ, 0 < b ∧ abundance b

structure Density (w : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ w
  nonneg : ∀ u, 0 ≤ w u
  even : ∀ u, w (-u) = w u
  support : tsupport w ⊆ Set.Ioo (-4 : ℝ) 4
  bound : ∀ u, w u ≤ 1 / 6
  mass : (∫ u, w u) = 1

def offset (Y : ℝ) (q : ℕ) := Real.log ((q : ℝ) / Y)

def weight (w : ℝ → ℝ) (Y : ℝ) (q : ℕ) : ℝ :=
  if q.Prime then Real.log q / q * w (offset Y q) else 0

def Z (w : ℝ → ℝ) (Y : ℝ) : ℝ := ∑' q, weight w Y q

def phase (t u : ℝ) : ℂ := Complex.exp (Complex.I * (t : ℂ) * u)

def phi (w : ℝ → ℝ) (Y t : ℝ) : ℂ :=
  ∑' q : ℕ, ((weight w Y q / Z w Y : ℝ) : ℂ) * phase t (offset Y q)

def psi (w : ℝ → ℝ) (t : ℝ) : ℂ := ∫ u, (w u : ℂ) * phase t u

/-- Lemma 3. One constant and one threshold for all real frequencies.
The bound for the largest atom is expressed pointwise for all primes. -/
def Lemma3 : Prop :=
  RiemannHypothesis → ∀ w, Density w →
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop,
    0 < Z w Y ∧
    |Z w Y - 1| ≤ C * Real.log Y ^ 2 / Real.sqrt Y ∧
    (∀ q : ℕ, q.Prime → weight w Y q / Z w Y ≤ C * Real.log Y / Y) ∧
    ∀ t : ℝ, ‖phi w Y t - psi w t‖ ≤
      C * (Real.log (2 + |t|) + Real.log Y ^ 2) / Real.sqrt Y

end CDHDLog
