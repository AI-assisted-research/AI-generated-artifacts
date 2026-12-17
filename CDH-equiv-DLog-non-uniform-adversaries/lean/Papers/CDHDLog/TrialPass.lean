import TrialMultiplier

/-! Framed hidden trial, conditional update and full inner loop. -/
noncomputable section
namespace CDHDLog.Machine.Public.Explicit
open Bits Bits.Regs
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {P : Presentation p}
    {a : Fin 4 → ZMod p} {x : ZMod p} {code : Fragment} {u : File} {xs ys : List P.G}

def retain := branch 0 (fun _ => false) fun yes => if yes then replace 2 else erase

theorem retain_ok (hp : 2 < p) (hP : outerCount p < p) (ha : a 0 ≠ 0)
    {i j : ℕ} (hi : i < innerCount p) (hj : j < outerCount p) (x : ZMod p) (u : File) :
    let r := multiplier a j i
    let v := trialWords a r (i+1) (j+1) (incumbent a x j (i+1)) u
    BitEffect retain (flagged (decide (IsSquare ((quintic a).eval (r*x)))) v)
      (atRest (loopWords a (i+1) (j+1) (incumbent a x j i) u)) (1+80*trialSize p) := by
  let r := multiplier a j i
  let z := incumbent a x j (i+1)
  apply exit (bit:=decide (IsSquare ((quintic a).eval (r*x)))) (tail:=[]) rfl rfl
  simp only [flagged,set0,loopWords]
  rw [incumbent_step a x hP ha hj hi]
  have := length_bits (i+1)
  have := length_bits (j+1)
  have := (word_bound r).trans_eq (order_length hp)
  have := (word_bound z).trans_eq (order_length hp)
  have hK : innerCount p + outerCount p + ell p + 1 = trialSize p := rfl
  by_cases hs : IsSquare ((quintic a).eval (multiplier a j i*x))
  · simp only [r,hs,ite_true,decide_true]
    have he := replace_ok [(i+1).bits,(j+1).bits] (word z) (word r)
      ((innerCount p).bits::(params a ++ u))
    simp only [load] at he
    exact he.mono (by omega)
  · simp only [r,hs,ite_false,decide_false,Bool.false_eq_true]
    exact (erase_ok (word r) [] [] _).mono (by omega)

def testMultiplier (code : Fragment) := (trialMultiplier.seq code).seq retain

def multiplierTime (p : ℕ) :=
  930000*(trialSize p)^3+100000000*(ell p+1)^4+(1+80*trialSize p)

theorem testMultiplier_ok (hp : 2 < p) (hP : outerCount p < p) (ha : a 0 ≠ 0)
    (ht : TrialBody P a x code u xs ys)
    {i j : ℕ} (hi : i < innerCount p) (hj : j < outerCount p) :
    Framed P (testMultiplier code)
      ⟨atRest (loopWords a (i+1) (j+1) (incumbent a x j (i+1)) u),xs,ys⟩
      ⟨atRest (loopWords a (i+1) (j+1) (incumbent a x j i) u),xs,ys⟩
      (multiplierTime p) (2*ell p+5) := by
  let z := incumbent a x j (i+1)
  have hm := trialMultiplier_ok hp a hP hi hj z u
  have hh := ht _ (multiplier_ne a hP ha hj i) (i+1) (j+1) (by omega) hi (by omega) hj z
  have he := ((Framed.bit hm xs ys).seq hh).seq (Framed.bit (retain_ok hp hP ha hi hj x u) xs ys)
  rw [zero_add,add_zero] at he
  exact he

def innerTrials (code : Fragment) := (pick 2).seq (countdown (testMultiplier code))

def innerTime (p : ℕ) := 70*trialSize p+(innerCount p*(2+multiplierTime p+70*innerCount p)+3)

def outerWords (a : Fin 4 → ZMod p) (x : ZMod p) (u : File) (j : ℕ) :=
  word (best a x j)::(innerCount p).bits::(params a ++ u)

theorem innerTrials_ok (hp : 2 < p) (hP : outerCount p < p) (ha : a 0 ≠ 0)
    (ht : TrialBody P a x code u xs ys) {j : ℕ} (hj : j < outerCount p) :
    Framed P (innerTrials code)
      ⟨atRest ((j+1).bits::outerWords a x u (j+1)),xs,ys⟩
      ⟨atRest ((j+1).bits::outerWords a x u j),xs,ys⟩
      (innerTime p) (innerCount p*(2*ell p+5)) := by
  let R := fun i => (j+1).bits::word (incumbent a x j i)::(innerCount p).bits::(params a ++ u)
  have he := Framed.countdown_ok R xs ys (innerCount p) (multiplierTime p)
    (fun _ => 2*ell p+5) (fun _ hi => testMultiplier_ok hp hP ha ht hi hj)
  unfold R at he
  rw [incumbent_first,incumbent_last a x hj,Finset.sum_const,Finset.card_range,smul_eq_mul] at he
  have hh := pick_ok [(j+1).bits,word (best a x (j+1))] (innerCount p).bits (params a ++ u)
  simp only [load] at hh
  have := (word_bound (best a x (j+1))).trans_eq (order_length hp)
  have := length_bits (innerCount p)
  have := length_bits (j+1)
  have hK : innerCount p + outerCount p + ell p + 1 = trialSize p := rfl
  have hw := (Framed.bit (hh.mono (show _ ≤ 70*trialSize p by omega)) xs ys).seq he
  rw [zero_add] at hw
  exact hw

#print axioms innerTrials_ok
end CDHDLog.Machine.Public.Explicit
