import Analytics

/-!
CDH–DLog, PDF pp. 5–7. Statements about rational divisor classes in
reduced coordinates. Existence and correctness of the group law and the
quoted external bounds remain obligations. No genus-two library is assumed.
-/
noncomputable section
namespace CDHDLog
open Polynomial Filter

def ell (p : ℕ) := Nat.clog 2 p

section
variable {p : ℕ} [Fact p.Prime]

def quintic (a : Fin 4 → ZMod p) : Polynomial (ZMod p) :=
  X^5 + C (a 3) * X^3 + C (a 2) * X^2 + C (a 1) * X + C (a 0)

abbrev Pol (p : ℕ) := Polynomial (ZMod p)

structure Reduced (f : Pol p) where
  u : Pol p
  v : Pol p
  monic : u.Monic
  small : u.natDegree ≤ 2
  lower : v.degree < u.degree
  divisor : u ∣ f - v^2

/-- Cantor reduction, repeated until the first coordinate has degree at most two.
The output monic polynomial is associated to the quotient. -/
inductive Reduce (f : Pol p) : Pol p → Pol p → Reduced f → Prop where
  | done (a : Reduced f) : Reduce f a.u a.v a
  | step {u v u' : Pol p} {a : Reduced f} :
      2 < u.natDegree → u ∣ f - v^2 →
      Associated u' ((f - v^2) / u) → u'.Monic →
      Reduce f u' ((-v) % u') a → Reduce f u v a

def Cantor {f : Pol p} (a b c : Reduced f) : Prop :=
  ∃ d e₁ e₂ e₃ : Pol p, d.Monic ∧ d ∣ a.u ∧ d ∣ b.u ∧ d ∣ a.v + b.v ∧
    d = e₁ * a.u + e₂ * b.u + e₃ * (a.v + b.v) ∧
    let u := (a.u * b.u) / d^2
    let v := e₁ * a.u * b.v + e₂ * b.u * a.v + e₃ * (a.v * b.v + f)
    d ∣ v ∧ Reduce f u ((v / d) % u) c

/-- Specify the law on the actual reduced pairs, including the identity. -/
structure Jacobian (f : Pol p) where
  [law : AddCommGroup (Reduced f)]
  [finite : Fintype (Reduced f)]
  zeroU : (0 : Reduced f).u = 1
  zeroV : (0 : Reduced f).v = 0
  addition : ∀ a b c : Reduced f, a + b = c ↔ Cantor a b c

/-- Local group structures are explicit so distinct choices cannot interfere. -/
def generates {f : Pol p} (J : Jacobian f) (a : Reduced f) : Prop :=
  letI := J.law
  ∀ c : Reduced f, ∃ d : ℕ, d • a = c

def cardJ {f : Pol p} (J : Jacobian f) : ℕ :=
  @Fintype.card (Reduced f) J.finite

def goodCurve (b : ℝ) (f : Pol p) (J : Jacobian f) : Prop :=
  Squarefree f ∧ (∀ x : ZMod p, f.eval x ≠ 0) ∧
  (∃ a, generates J a) ∧ Odd (cardJ J) ∧ Squarefree (cardJ J) ∧
  (cardJ J : ℝ) ∈ interval ((p : ℝ)^2) ∧
  ∀ q : ℕ, q.Prime → q ∣ cardJ J →
    16 * b * Real.log p ^ 4 ≤ (q : ℝ) ∧ (q : ℝ) ≤ Real.log p ^ 4

def pointGenerates {f : Pol p} (J : Jacobian f) (x y : ZMod p) : Prop :=
  ∃ a : Reduced f, a.u = X - C x ∧ a.v = C y ∧ generates J a

def exceptions {f : Pol p} (J : Jacobian f) : Set (ZMod p × ZMod p) :=
  {z | z.2 ^ 2 = f.eval z.1 ∧ ¬ pointGenerates J z.1 z.2}

/-- Greedy choice by least positive representative among nonzero residues. -/
def available (f : Pol p) (c : Fin (ell p) → ZMod p) (j : Fin (ell p)) (r : ZMod p) : Prop :=
  r ≠ 0 ∧ ∀ i, i < j → IsCoprime (f.comp (C (c i) * X)) (f.comp (C r * X))

def greedy (f : Pol p) (c : Fin (ell p) → ZMod p) : Prop :=
  ∀ j, available f c j (c j) ∧ ∀ r, available f c j r → (c j).val ≤ r.val

def coordinates {f : Pol p} (J : Jacobian f) (c : Fin (ell p) → ZMod p) : Prop :=
  let h := f.eval 0
  greedy f c ∧ f.eval 1 ≠ 0 ∧ IsSquare (f.eval 1) ∧
  (∀ y : ZMod p, y^2 = f.eval 1 → pointGenerates J 1 y) ∧
  (∃ j : Fin (ell p), ¬ IsSquare (h + (j.val : ZMod p))) ∧
  ∀ a : ZMod p, a ≠ 0 → ∃ j : Fin (ell p), ∃ i : Fin (1000 * ell p ^ 2),
    IsSquare (f.eval (c j * h ^ i.val * a))
end

/-- Corollary 4, with the same positive b as in Proposition 2. -/
def Corollary4 : Prop :=
  ∀ b : ℝ, 0 < b → abundance b → ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
    ∃ (a : Fin 4 → ZMod p) (J : Jacobian (quintic a)), goodCurve b _ J

/-- Lemma 5. The exceptional set is o(p), uniformly over qualifying models. -/
def Lemma5 : Prop :=
  ∀ b : ℝ, 0 < b → ∀ ε : ℝ, 0 < ε → ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
    ∀ (a : Fin 4 → ZMod p) (J : Jacobian (quintic a)), goodCurve b _ J →
    ((exceptions J).ncard : ℝ) ≤ ε * p

/-- Proposition 7. Lemma 6 is treated separately in Ratio.lean. -/
def Proposition7 : Prop :=
  ∀ b : ℝ, 0 < b → abundance b → ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
    ∃ (a : Fin 4 → ZMod p) (J : Jacobian (quintic a)),
      goodCurve b _ J ∧ ∃ c, coordinates J c

end CDHDLog
