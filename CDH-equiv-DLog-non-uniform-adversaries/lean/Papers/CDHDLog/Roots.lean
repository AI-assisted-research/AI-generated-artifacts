import Implicit
import Advice

/-! Implicit square roots, PDF §5.1. The residual and proposed root are
updated together after each binary digit, so there is no discrete-log gate. -/
noncomputable section
namespace CDHDLog.Implicit
open scoped Classical

variable {p : ℕ} [Fact p.Prime] (P : Presentation p)

/-- After the j-th correction the residual w is a 2^k-th root of unity,
u has 2^k-th power −1, and r² = v w. A nontrivial next bit is removed
by replacing r with ru and w with wu². The counter charges all products. -/
def correct {G : Type} (O : G → G → G) (one : G) : ℕ → G → G → G → G × ℕ
  | 0, _, _, r => (r,0)
  | k+1, u, w, r =>
    let q := power O one w (2^k).bits
    let u' := O u u
    if q.1 = one then
      let z := correct O one k u' w r
      (z.1, q.2 + 1 + z.2)
    else
      let z := correct O one k u' (O w u') (O r u)
      (z.1, q.2 + 3 + z.2)

theorem one_label : P.label 1 = P.g := by
  let := P.group
  rw [P.power, ZMod.val_one, pow_one]

theorem correct_spec (v : ZMod p) (k : ℕ) (u w r : ZMod p)
    (hu : u^(2^k) = -1) (hw : w^(2^k) = 1) (hr : r^2 = v*w) :
    let z := correct (cdh P) P.g k (P.label u) (P.label w) (P.label r)
    ∃ a : ZMod p, z.1 = P.label a ∧ a^2 = v ∧ z.2 ≤ k*(k+1)+3*k := by
  induction k generalizing u w r with
  | zero =>
    simp at hw
    exact ⟨r, rfl, by simpa [hw] using hr, le_rfl⟩
  | succ k ih =>
    have hu' : (u*u)^(2^k) = -1 := by rw [← sq, ← pow_mul, ← pow_succ', hu]
    have hw' : w^(2^k) = 1 ∨ w^(2^k) = -1 := by
      rw [← sq_eq_one_iff, ← pow_mul, ← pow_succ]
      exact hw
    obtain ⟨he,hc⟩ := power_correct P w (2^k)
    have hlen : (2^k : ℕ).bits.length ≤ k+1 := by
      rw [Nat.size_eq_bits_len, Nat.size_le]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    have hb := hc.trans (Nat.mul_le_mul_left 2 hlen)
    simp only [correct, he, product]
    by_cases h : w^(2^k) = 1
    · rw [ite_eq_left (show P.label (w^(2^k)) = P.g by rw [h, one_label])]
      obtain ⟨a,ha,hs,hq⟩ := ih (u*u) w r hu' h hr
      exact ⟨a,ha,hs,by nlinarith⟩
    · rw [ite_eq_right (show P.label (w^(2^k)) ≠ P.g by
        rw [← one_label P]; exact fun e => h (P.label.injective e))]
      have hm : (w*(u*u))^(2^k) = 1 := by
        rw [mul_pow, hw'.resolve_left h, hu', neg_mul_neg, one_mul]
      have hr' : (r*u)^2 = v*(w*(u*u)) := by rw [mul_pow, hr]; ring
      obtain ⟨a,ha,hs,hq⟩ := ih (u*u) (w*(u*u)) (r*u) hu' hm hr'
      exact ⟨a,ha,hs,by nlinarith⟩

/-- For odd p, p/2 is (p−1)/2. Split this integer as 2^k m with odd m. -/
def depth (p : ℕ) := (p/2).factorization 2
def oddPart (p : ℕ) := (p/2) / 2^depth p

def sqrtLabel (ξ : ZMod p) (x : P.G) : P.G × ℕ :=
  if x = P.label 0 then (x, 0) else
  let m := oddPart p
  let u := power (cdh P) P.g (P.label ξ) m.bits
  let w := power (cdh P) P.g x m.bits
  let r := power (cdh P) P.g x ((m+1)/2).bits
  let z := correct (cdh P) P.g (depth p) u.1 w.1 r.1
  (z.1, u.2 + w.2 + r.2 + z.2)

theorem sqrt_spec (ξ : ZMod p) (hξ : ¬IsSquare ξ) (v : ZMod p) (hv : IsSquare v) :
    let z := sqrtLabel P ξ (P.label v)
    ∃ a : ZMod p, z.1 = P.label a ∧ a^2 = v ∧ z.2 ≤ ell p ^ 2 + 10 * ell p := by
  by_cases h : v = 0
  · subst v
    exact ⟨0, by simp [sqrtLabel], by simp, by simp [sqrtLabel]⟩
  have hn : ξ ≠ 0 := fun e => hξ (e.symm ▸ IsSquare.zero)
  have hp := (Fact.out : p.Prime).one_lt
  let k := depth p
  let m := oddPart p
  have hd : 2^k * m = p/2 := Nat.ordProj_mul_ordCompl_eq_self (p/2) 2
  have hm : Odd m := Nat.not_even_iff_odd.mp (by
    rw [even_iff_two_dvd]
    exact Nat.not_dvd_ordCompl Nat.prime_two (show p / 2 ≠ 0 by omega))
  have hu : (ξ^m)^(2^k) = -1 := by
    rw [← pow_mul, mul_comm, hd]
    exact (ZMod.pow_div_two_eq_neg_one_or_one p hn).resolve_left
      (fun he => hξ ((ZMod.euler_criterion p hn).mpr he))
  have hw : (v^m)^(2^k) = 1 := by
    rw [← pow_mul, mul_comm, hd]
    exact (ZMod.euler_criterion p h).mp hv
  have hr : (v^((m+1)/2))^2 = v * v^m := by
    rw [← pow_mul, show (m+1)/2 * 2 = m+1 by rw [Nat.odd_iff] at hm; omega, pow_succ']
  obtain ⟨a,ha,hs,hq⟩ := correct_spec P v k _ _ _ hu hw hr
  have he : p ≤ 2 ^ ell p := Nat.le_pow_clog (by decide : 1 < 2) p
  have hm' : m < p := by
    have := Nat.le_mul_of_pos_left m (by positivity : 0 < 2^k)
    omega
  have hk : k ≤ ell p := by
    have hpos : 0 < m := hm.pos
    have := Nat.le_mul_of_pos_right (2^k) hpos
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  have hlen (i : ℕ) (hi : i < p) : i.bits.length ≤ ell p := by
    rw [Nat.size_eq_bits_len, Nat.size_le]
    exact hi.trans_le he
  obtain ⟨eu,cu⟩ := power_correct P ξ m
  obtain ⟨ew,cw⟩ := power_correct P v m
  obtain ⟨er,cr⟩ := power_correct P v ((m+1)/2)
  have hv0 : P.label v ≠ P.label 0 := fun e => h (P.label.injective e)
  simp only [sqrtLabel, ite_eq_right hv0, show oddPart p = m from rfl, eu,ew,er]
  refine ⟨a,ha,hs,?_⟩
  have hh := hlen m hm'
  have hj := hlen ((m+1)/2) (by omega)
  change _ + (correct _ _ k _ _ _).2 ≤ _
  nlinarith [Nat.mul_self_le_mul_self hk]

#print axioms sqrt_spec
/-- Euler's criterion on an opaque label uses one equality test for
zero, one public power, and a final comparison with the generator. -/
def squareTest (x : P.G) : Bool :=
  decide (x = P.label 0 ∨ (power (cdh P) P.g x (p/2).bits).1 = P.g)

theorem square_test (x : ZMod p) :
    squareTest P (P.label x) = true ↔ IsSquare x := by
  rw [squareTest, decide_eq_true_eq, (power_correct P x (p/2)).1]
  by_cases h : x = 0
  · simp [h, IsSquare.zero]
  rw [← one_label P, equal, equal, or_iff_right h, ZMod.euler_criterion p h]

/-- Search the prescribed public h+j offsets, using Euler's criterion. -/
def nonsquare (h : ZMod p) : ZMod p :=
  let xs := (List.range (ell p)).map (fun i : ℕ => h + (i : ZMod p))
  (xs.find? (fun z => decide (z ≠ 0 ∧ z^(p/2) ≠ 1))).getD 0

theorem nonsquare_correct (h : ZMod p)
    (hs : ∃ j : Fin (ell p), ¬ IsSquare (h + (j.val : ZMod p))) :
    ¬IsSquare (nonsquare h) := by
  dsimp only [nonsquare]
  cases he : List.find? (fun z : ZMod p => decide (z ≠ 0 ∧ z^(p/2) ≠ 1)) ((List.range (ell p)).map (fun i : ℕ => h + (i : ZMod p))) with
  | none =>
    obtain ⟨j,hj⟩ := hs
    have hu : h + (j.val : ZMod p) ≠ 0 := by
      intro e
      exact hj (by rw [e]; exact IsSquare.zero)
    have hmem : h + (j.val : ZMod p) ∈ (List.range (ell p)).map (fun i : ℕ => h + (i : ZMod p)) :=
      List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩
    have hbad := List.find?_eq_none.mp he _ hmem
    rw [decide_eq_true_eq] at hbad
    exact False.elim (hbad ⟨hu, fun e => hj ((ZMod.euler_criterion p hu).mpr e)⟩)
  | some z =>
    have hz : z ≠ 0 ∧ z^(p/2) ≠ 1 := by simpa using List.find?_some he
    exact fun h => hz.2 ((ZMod.euler_criterion p hz.1).mp h)

/-- The inverse labeling map here denotes the meaning of the output
wire. The square-root algorithm itself is sqrtLabel. -/
def root (h x : ZMod p) :=
  P.label.symm (sqrtLabel P (nonsquare h) (P.label x)).1

theorem root_correct (h : ZMod p)
    (hs : ∃ j : Fin (ell p), ¬ IsSquare (h + (j.val : ZMod p))) :
    ∀ x, IsSquare x → (root P h x)^2 = x := by
  intro x hx
  obtain ⟨a,ha,he,_⟩ := sqrt_spec P _ (nonsquare_correct h hs) x hx
  
  rw [root, ha, Equiv.symm_apply_apply, he]

open Filter Circuits

/-- All sufficiently large primes, with the explicit coefficient advice
and the root routine above. The full machine compiler remains open. -/
theorem recovery_with_roots (h7 : Proposition7) {b : ℝ} (hb : 0 < b) (ha : abundance b) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∃ σ : Bits, σ.length = 4 * ell p ∧
      let f := quintic (parse p σ)
      ∃ (J : Jacobian f) (c : Fin (ell p) → ZMod p),
        goodCurve b f J ∧ (∀ d, greedy f d → d = c) ∧
        ∃ hc : coordinates J c, ∀ P : Presentation p,
          let r := root P (f.eval 0)
          let hr := root_correct P (f.eval 0) hc.2.2.2.2.1
          ∀ x : ZMod p, recover J (affine f 1 (r (f.eval 1)) (hr _ hc.2.2.1)) c r x = x := by
  filter_upwards [semantic_recovery h7 hb ha] with p hp
  intro inst
  obtain ⟨σ,hs,J,c,hg,hd,hc,hr⟩ := hp
  exact ⟨σ,hs,J,c,hg,hd,hc,fun P => hr _ (root_correct P _ hc.2.2.2.2.1)⟩

#print axioms square_test
#print axioms recovery_with_roots
end CDHDLog.Implicit
