import CompareLabel
import ReadAdvice

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5.2. Compare a public word list to a visible bank of hidden labels.
Only ordinary group operations and equality occur.
-/
noncomputable section
namespace CDHDLog.Machine.Public.Labels
open Bits Bits.Regs
open scoped Classical

def compareList : ℕ → ℕ → Fragment
  | _,0 => write 0 true
  | i,n+1 => compareAt i (compareList (i+1) n) (reject n)

variable {p : ℕ} [Fact p.Prime] (P : Presentation p)
  (xs ys : List P.G) (r : File)

theorem compare_list (hp : 2 < p) (i : ℕ) (as bs : List (ZMod p))
    (hl : as.length = bs.length) (hi : i+as.length ≤ 14)
    (hh : ∀ j (hj : j < bs.length), xs[i+j]? = some (P.label bs[j])) :
    Effect P (compareList i as.length)
      ⟨atRest (as.map Explicit.word ++ r),P.g::xs,ys⟩
      ⟨rest r (decide (as=bs)),P.g::xs,ys⟩ (400*(as.length+1)*weight p) 0 := by
  have hw := weight_pos p
  have hm := weight_length p
  rw [order_length hp] at hm
  induction as generalizing i bs with
  | nil =>
    have hb : bs = [] := List.length_eq_zero_iff.mp hl.symm
    subst bs
    simp only [decide_true,List.map_nil,List.nil_append,List.length_nil,compareList]
    exact (report_ok P xs ys r true).mono (by omega) le_rfl
  | cons a as ih =>
    cases bs with
    | nil => simp at hl
    | cons b bs =>
      have hb : xs[i]? = some (P.label b) := hh 0 (by simp)
      rw [List.length_cons] at hi
      have hh' : ∀ j (hj : j < bs.length), xs[(i+1)+j]? = some (P.label bs[j]) := by
        intro j hj
        rw [show i+1+j = i+(j+1) by omega]
        exact hh (j+1) (by simp [hj])
      have hbranch : Effect P (if a=b then compareList (i+1) as.length else reject as.length)
          ⟨atRest (as.map Explicit.word ++ r),P.g::xs,ys⟩
          ⟨rest r (decide (a::as=b::bs)),P.g::xs,ys⟩ (400*(as.length+1)*weight p) 0 := by
        split
        · rename_i e
          simpa only [e,List.cons.injEq,true_and] using
            ih (i+1) bs (by simpa using hl) (by omega) hh'
        · rename_i e
          simp only [List.cons.injEq,e,false_and,decide_false]
          have hsmall : Explicit.Small p (as.map Explicit.word) := by
            intro w hw
            obtain ⟨z,_,rfl⟩ := List.mem_map.mp hw
            exact Explicit.word_bound z
          have hr := hsmall.load_bound
          rw [List.length_map] at hr
          exact (reject_ok P xs ys r as).mono (by nlinarith) le_rfl
      have he := compare_ok P xs ys a b _ hb hbranch
      simp only [List.map_cons,List.cons_append,List.length_cons,compareList]
      apply he.mono
      · nlinarith
      · exact le_rfl

#print axioms compare_list
end CDHDLog.Machine.Public.Labels
