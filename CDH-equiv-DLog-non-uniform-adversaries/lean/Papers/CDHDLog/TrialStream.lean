import GeneratorInputs
import Candidates
import CRTBody

/-! Running incumbent for the two descending counters. Visiting the
candidate list backwards and overwriting on each success implements
the specified first match. -/
noncomputable section
namespace CDHDLog.Machine.Public.Explicit
open Bits Bits.Regs
open scoped Classical

variable {p : ℕ} [Fact p.Prime] (P : Presentation p)
    (a : Fin 4 → ZMod p) (x : ZMod p)

def innerCount (p : ℕ) := 1000*ell p^2
def outerCount (p : ℕ) := 25*ell p

def trialWords (r : ZMod p) (i j : ℕ) (z : ZMod p) (u : File) :=
  word r::i.bits::j.bits::word z::(innerCount p).bits::(params a ++ u)

def TrialBody (code : Fragment) (u : File) (xs ys : List P.G) : Prop :=
  ∀ (r : ZMod p), r ≠ 0 → ∀ i j : ℕ, 0 < i → i ≤ innerCount p → 0 < j → j ≤ outerCount p →
    ∀ z : ZMod p,
      let v := trialWords a r i j z u
      Framed P code ⟨atRest v,xs,ys⟩
        ⟨flagged (decide (IsSquare ((quintic a).eval (r*x)))) v,xs,ys⟩
        (100000000*(ell p+1)^4) (2*ell p+5)

def multiplier (j i : ℕ) : ZMod p := ((j+1 : ℕ) : ZMod p)*(a 0)^i

def outerRest (j : ℕ) : List (ZMod p) :=
  (List.range' j (outerCount p-j)).flatMap fun t =>
    (List.range (innerCount p)).map (multiplier a t)

def innerRest (j i : ℕ) : List (ZMod p) :=
  ((List.range' i (innerCount p-i)).map (multiplier a j)) ++ outerRest a (j+1)

def chosen (rs : List (ZMod p)) :=
  (rs.find? fun r => decide (r ≠ 0 ∧ IsSquare ((quintic a).eval (r*x)))).getD 0

def best (j : ℕ) := chosen a x (outerRest a j)
def incumbent (j i : ℕ) := chosen a x (innerRest a j i)

theorem best_first : best a x (outerCount p) = 0 := by simp [best,chosen,outerRest]

theorem best_last : best a x 0 = (selectCandidate (quintic a) x).getD 0 := by
  have he : (quintic a).eval 0 = a 0 := by simp [quintic]
  simp only [best,chosen,outerRest,outerCount,innerCount,selectCandidate,candidates,
    List.range_eq_range',Nat.sub_zero,he]
  rfl

theorem incumbent_first (j : ℕ) : incumbent a x j (innerCount p) = best a x (j+1) := by
  simp [incumbent,best,innerRest]

theorem incumbent_last {j : ℕ} (hj : j < outerCount p) : incumbent a x j 0 = best a x j := by
  unfold incumbent innerRest best
  have he : outerRest a j = (List.range (innerCount p)).map (multiplier a j) ++ outerRest a (j+1) := by
    unfold outerRest
    rw [show outerCount p-j = (outerCount p-(j+1))+1 by omega,List.range'_succ,List.flatMap_cons]
  rw [he,Nat.sub_zero,List.range_eq_range']

theorem multiplier_ne (hp : outerCount p < p) (ha : a 0 ≠ 0)
    {j : ℕ} (hj : j < outerCount p) (i : ℕ) : multiplier a j i ≠ 0 := by
  apply mul_ne_zero _ (pow_ne_zero _ ha)
  rw [Ne,ZMod.natCast_eq_zero_iff]
  exact fun h => (Nat.le_of_dvd (by omega) h).not_gt (by omega)

theorem incumbent_step (hp : outerCount p < p) (ha : a 0 ≠ 0)
    {j i : ℕ} (hj : j < outerCount p) (hi : i < innerCount p) :
    incumbent a x j i = if IsSquare ((quintic a).eval (multiplier a j i*x))
      then multiplier a j i else incumbent a x j (i+1) := by
  have he : innerRest a j i = multiplier a j i :: innerRest a j (i+1) := by
    unfold innerRest
    rw [show innerCount p-i = (innerCount p-(i+1))+1 by omega,List.range'_succ,List.map_cons,List.cons_append]
  unfold incumbent chosen
  rw [he,List.find?_cons]
  split_ifs with hs <;> simp [hs,multiplier_ne a hp ha hj i]

#print axioms incumbent_step
end CDHDLog.Machine.Public.Explicit
