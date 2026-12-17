import TrialCounts

/-! Full multiplier search under an explicit framed trial callback. -/
noncomputable section
namespace CDHDLog.Machine.Public.Explicit
open Bits Bits.Regs Polynomial

def trialSearch (code : Fragment) :=
  (initializeTrials.seq (countdown (innerTrials code))).seq under

def searchTime : Polynomial ℕ :=
  let m := 1000*X^2
  let n := 25*X
  let k := m+n+X+1
  let t := 930000*k^3 + 100000000*(X+1)^4 + (1+80*k)
  let s := 70*k + (m*(2+t+70*m)+3)
  300000*(X+1)^2+(n*(2+s+70*n)+3)+20*k

theorem search_time (p : ℕ) :
    searchTime.eval (ell p) =
      300000*(ell p+1)^2+(outerCount p*(2+innerTime p+70*outerCount p)+3)+20*trialSize p := by
  simp only [searchTime,outerCount,innerTime,innerCount,multiplierTime,trialSize,
    eval_add,eval_mul,eval_pow,eval_X,eval_one,eval_ofNat]

variable {p : ℕ} [Fact p.Prime] {P : Presentation p}
    {a : Fin 4 → ZMod p} {x : ZMod p} {code : Fragment} {u : File} {xs ys : List P.G}

theorem trialSearch_ok (hp : 2 < p) (hP : outerCount p < p) (ha : a 0 ≠ 0)
    (ht : TrialBody P a x code u xs ys) :
    Framed P (trialSearch code) ⟨atRest (params a ++ u),xs,ys⟩
      ⟨atRest (word (best a x 0)::(params a ++ u)),xs,ys⟩
      (searchTime.eval (ell p)) (175000*ell p^4) := by
  have hh := Framed.countdown_ok (outerWords a x u) xs ys (outerCount p) (innerTime p)
    (fun _ => innerCount p*(2*ell p+5)) (fun _ hj => innerTrials_ok hp hP ha ht hj)
  rw [Finset.sum_const,Finset.card_range,smul_eq_mul] at hh
  have hu := under_ok (word (best a x 0)) (innerCount p).bits (params a ++ u)
  have he := ((Framed.bit (initializeTrials_ok hp a x u) xs ys).seq hh).seq (Framed.bit hu xs ys)
  apply he.mono
  · rw [search_time]
    have := (word_bound (best a x 0)).trans_eq (order_length hp)
    have := length_bits (innerCount p)
    unfold trialSize
    omega
  · rw [add_zero,zero_add]
    have h := candidate_budget (quintic a)
    rw [candidate_count] at h
    convert h using 1
    unfold outerCount innerCount
    ring

theorem trialSearch_success (hp : 2 < p) (hP : outerCount p < p) (ht : TrialBody P a x code u xs ys)
    {b : ℝ} (J : Jacobian (quintic a)) (hg : goodCurve b _ J)
    {c : Fin (ell p) → ZMod p} (hc : coordinates J c) (hx : x ≠ 0) :
    ∃ r : ZMod p, r ≠ 0 ∧ IsSquare ((quintic a).eval (r*x)) ∧
      Framed P (trialSearch code) ⟨atRest (params a ++ u),xs,ys⟩
        ⟨atRest (word r::(params a ++ u)),xs,ys⟩
        (searchTime.eval (ell p)) (175000*ell p^4) := by
  have ha : a 0 ≠ 0 := by simpa [quintic] using hg.2.1 0
  have hf : (quintic a).natDegree = 5 := by
    unfold quintic
    compute_degree!
  obtain ⟨r,hr,hn,hs⟩ := select_success hf J hg c hc x hx
  refine ⟨r,hn,hs,?_⟩
  have he := trialSearch_ok hp hP ha ht
  rw [best_last,hr] at he
  exact he

#print axioms trialSearch_success
end CDHDLog.Machine.Public.Explicit
