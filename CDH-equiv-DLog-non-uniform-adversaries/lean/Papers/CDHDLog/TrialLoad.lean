import TrialCommand

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5.2. Fetch public coefficients and trial multipliers and convert them
to ordinary group labels, keeping the complete public register file.
-/
noncomputable section
namespace CDHDLog.Machine.Public.Labels
open Bits Bits.Regs Explicit

def fromWord (k : ℕ) := (pick k).seq pushAux
def loadCoeffs (k : ℕ) := (((fromWord k).seq (fromWord (k+1))).seq
  (fromWord (k+2))).seq (fromWord (k+3))

variable {p : ℕ} [Fact p.Prime] (P : Presentation p)
    (a : Fin 4 → ZMod p) (xs ys : List P.G)

theorem fromWord_ok (hp : 2 < p) (u : File) (x : ZMod p) (r : File) :
    let bs := atRest (u++word x::r)
    Framed P (fromWord u.length) ⟨bs,P.g::xs,ys⟩ ⟨bs,P.g::xs,P.label x::ys⟩
      (2*load u+20*ell p+20) 0 := by
  apply Framed.of_effect
  intro tail
  have hh := ((pick_ok u (word x) r) p P (P.g::(xs++tail)) ys).seq
    (aux_ok P (xs++tail) ys x _)
  have := (word_bound x).trans_eq (order_length hp)
  exact hh.mono (by omega) le_rfl

def curveAux (ys : List P.G) :=
  P.label (a 3)::P.label (a 2)::P.label (a 1)::P.label (a 0)::ys

theorem loadCoeffs_ok (hp : 2 < p) (u r : File) :
    let bs := atRest (u++(coefficients a++r))
    Framed P (loadCoeffs u.length) ⟨bs,P.g::xs,ys⟩ ⟨bs,P.g::xs,curveAux P a ys⟩
      (8*load u+200*(ell p+1)) 0 := by
  have h₀ := fromWord_ok P xs ys hp u (a 0) (word (a 1)::word (a 2)::word (a 3)::r)
  have h₁ := fromWord_ok P xs (P.label (a 0)::ys) hp
    (u++[word (a 0)]) (a 1) (word (a 2)::word (a 3)::r)
  have h₂ := fromWord_ok P xs (P.label (a 1)::P.label (a 0)::ys) hp
    (u++[word (a 0),word (a 1)]) (a 2) (word (a 3)::r)
  have h₃ := fromWord_ok P xs (P.label (a 2)::P.label (a 1)::P.label (a 0)::ys) hp
    (u++[word (a 0),word (a 1),word (a 2)]) (a 3) r
  simp only [List.append_assoc,List.cons_append,List.nil_append,List.length_append,
    List.length_cons,List.length_nil,load_append,load] at h₁ h₂ h₃
  have hh := ((h₀.seq h₁).seq h₂).seq h₃
  have hw (i : Fin 4) := (word_bound (a i)).trans_eq (order_length hp)
  apply hh.mono
  · have := hw 0
    have := hw 1
    have := hw 2
    omega
  · exact le_rfl

def loadTrial := ((((putAt 0).seq (loadCoeffs 7)).seq (fromWord 0)).seq (pick 5))
def tryPoint := loadTrial.seq trialCore

theorem loadTrial_ok (hp : 2 < p) (r z : ZMod p) (i j : ℕ)
    (hi : i ≤ innerCount p) (hj : j ≤ outerCount p) (u : File) :
    let v := trialWords a r i j z u
    Framed P loadTrial ⟨atRest v,P.g::xs,ys⟩
      ⟨atRest (p.bits::v),P.g::xs,coeffs P a r (P.g::ys)⟩
      (1000000*(ell p+1)^2) 0 := by
  let v := trialWords a r i j z u
  let pre := [word r,i.bits,j.bits,word z,(innerCount p).bits]
  let rem := word (twist a)::(RootCode.schedule p).reverse::u
  have h₀ : Framed P (putAt 0) ⟨atRest v,P.g::xs,ys⟩ ⟨atRest v,P.g::xs,P.g::ys⟩ 2 0 :=
    Framed.of_effect (fun tail => putAt_ok P (atRest v) P.g (P.g::(xs++tail)) ys 0 rfl)
  have h₁ := loadCoeffs_ok P a xs (P.g::ys) hp (pre++[p.bits,(ell p).bits]) rem
  have h₂ := fromWord_ok P xs (curveAux P a (P.g::ys)) hp [] r
    (i.bits::j.bits::word z::(innerCount p).bits::(params a++u))
  have h₃ := pick_ok pre p.bits ((ell p).bits::(coefficients a++rem))
  simp only [List.append_assoc,params,dataWords,List.cons_append,List.nil_append,
    pre,List.length_cons,List.length_nil,load] at h₁ h₂ h₃
  have he := ((h₀.seq h₁).seq h₂).seq (Framed.bit h₃ _ _)
  apply he.mono
  · have := (word_bound r).trans_eq (order_length hp)
    have := (word_bound z).trans_eq (order_length hp)
    have := length_bits (ell p)
    have := (length_bits i).trans hi
    have := (length_bits j).trans hj
    have := length_bits (innerCount p)
    rw [order_length hp]
    unfold innerCount outerCount at *
    nlinarith
  · exact le_rfl

theorem tryPoint_ok (hp : 2 < p) (x : ZMod p)
    {β : ℝ} (J : Jacobian (quintic a)) (hg : goodCurve β _ J) (u : File) :
    TrialBody P a x tryPoint u (P.g::P.label x::xs) ys := by
  intro r _ i j _ hi _ hj z
  have hh := loadTrial_ok P a (P.label x::xs) ys hp r z i j hi hj u
  have ht := trialCore_ok P a x r (trialWords a r i j z u) xs ys J hg hp
  apply (hh.seq ht).mono
  · have := Nat.pow_le_pow_right (show 0 < ell p+1 by omega) (by decide : 2 ≤ 4)
    nlinarith
  · omega

#print axioms tryPoint_ok
end CDHDLog.Machine.Public.Labels
