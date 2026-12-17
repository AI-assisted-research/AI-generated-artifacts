import TrialStream
import LabelAccess

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5.2. The actual hidden square-test command, including bit loading,
branch emission, stack cleanup and retention of the original challenge.
-/
noncomputable section
namespace CDHDLog.Machine.Public.Labels
open Bits Bits.Regs
open scoped Classical

def trial : Fragment where
  width := 3
  emit i j := [.trial 0 (i+1) (i+2),.basic (.put 0 true j),.basic (.put 0 false j)]
  sized _ _ := rfl

variable {p : ℕ} [Fact p.Prime] (P : Presentation p)
    (a : Fin 4 → ZMod p) (x r : ZMod p) (u : File) (xs ys : List P.G)
    {β : ℝ} (J : Jacobian (quintic a)) (hg : goodCurve β _ J)
include J hg

theorem trial_ok :
    let v := (quintic a).eval (r*x)
    Effect P trial
      ⟨words (p/2).bits.reverse [] [] (encode u),P.label x::P.g::xs,coeffs P a r (P.g::ys)⟩
      ⟨flagged (decide (IsSquare v)) u,P.g::P.label (v^(p/2))::xs,ys⟩
      (7*ell p+28) (2*ell p+5) := by
  let v := (quintic a).eval (r*x)
  dsimp only
  intro s i j hs out T D he
  rw [show 7*ell p+28+T = 7*ell p+27+(1+T) by omega]
  have hi : s[i]? = some (.trial 0 (i+1) (i+2)) := hs.head
  have ha : s[i+1]? = some (.basic (.put 0 true j)) := hs.tail.head
  have hb : s[i+2]? = some (.basic (.put 0 false j)) := hs.tail.tail.head
  have hu : words (p/2).bits.reverse [] [] (encode u) =
      Function.update (atRest u) (0:Tape) (p/2).bits.reverse := (set0 _ _ _ _ _).symm
  rw [hu]
  apply Exec.trial (a := a) (x := x) (r := r) J hg hi
  by_cases h : IsSquare ((quintic a).eval (r*x))
  · rw [ite_eq_left h]
    rw [decide_eq_true h] at he
    refine .basic ha ?_ he
    simp only [basicStep,Frame.atPc,step,List.getElem?_cons_zero,Basic.emit,
      Bind.bind,Option.bind,pure,id_eq,atRest,set0,flagged]
    rfl
  · rw [ite_eq_right h]
    rw [decide_eq_false h] at he
    refine .basic hb ?_ he
    simp only [basicStep,Frame.atPc,step,List.getElem?_cons_zero,Basic.emit,
      Bind.bind,Option.bind,pure,id_eq,atRest,set0,flagged]
    rfl

omit J hg in
theorem exponent_load (hp : 2 < p) :
    BitEffect ((halfWord.seq (pop 3 1)).seq (move 1 0)) (atRest (p.bits::u))
      (words (p/2).bits.reverse [] [] (encode u)) (11*ell p+12) := by
  have he := reverse_into (i := 1) (j := 0) (by decide)
    (words [] [] [] (encode u)) (p/2).bits []
  rw [pair,set1,set0,pair,set1,set0,List.append_nil] at he
  have hh := ((halfWord_ok hp u).seq (read1 _ _ _ _)).seq he
  apply hh.mono
  have := bits_mono (Nat.div_le_self p 2)
  have := order_length hp
  omega

def trialCore := (((((halfWord.seq (pop 3 1)).seq (move 1 0)).seq (duplicate 1)).seq trial).seq swap).seq discard

theorem trialCore_ok (hp : 2 < p) :
    Framed P trialCore
      ⟨atRest (p.bits::u),P.g::P.label x::xs,coeffs P a r (P.g::ys)⟩
      ⟨flagged (decide (IsSquare ((quintic a).eval (r*x)))) u,P.g::P.label x::xs,ys⟩
      (18*ell p+81) (2*ell p+5) := by
  apply Framed.of_effect
  intro tail
  have hh := exponent_load u hp p P (P.g::P.label x::(xs++tail)) (coeffs P a r (P.g::ys))
  have hd := duplicate_ok P (words (p/2).bits.reverse [] [] (encode u)) (P.label x)
    (P.g::P.label x::(xs++tail)) (coeffs P a r (P.g::ys)) 1 rfl
  have hr := trial_ok P a x r u (P.label x::(xs++tail)) ys J hg
  have he := ((((hh.seq hd).seq hr).seq (swap_ok P _ _ _ _ _)).seq (discard_ok P _ _ _ _ _))
  apply he.mono <;> omega

#print axioms trialCore_ok
end CDHDLog.Machine.Public.Labels
