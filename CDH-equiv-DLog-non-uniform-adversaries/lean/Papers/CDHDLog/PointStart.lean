import PointAux

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5.2. Horner evaluation and input preparation for the hidden square root.
Five CDH calls are sufficient for this stage, independently of p.
-/
noncomputable section
namespace CDHDLog.Machine.Public.Labels
open Bits Bits.Regs Explicit Hidden

def start := ((padRoot.seq save).seq horner).seq startRoot
def setPoint := ((((scale.seq pointPrefix).seq (fromWord 7)).seq (loadCoeffs 3)).seq start)

variable {p : ℕ} [Fact p.Prime] (P : Presentation p)
    (a : Fin 4 → ZMod p) (x r : ZMod p)
    (bs : Stacks) (ys : List P.G)

def rootInputs :=
  handles P (RootCode.slots (RootCode.init (Implicit.nonsquare (a 0)) ((quintic a).eval x)))

theorem root_inputs :
    rootInputs P a x = [P.g,P.label 0,P.label (twist a),P.label ((quintic a).eval x),P.g,P.label 0] := by
  simp [rootInputs,handles,RootCode.slots,RootCode.init,twist,List.ofFn_succ,Implicit.one_label]

theorem start_ok :
    Framed P start ⟨bs,[P.g,P.label x],curveAux P a (P.label (twist a)::ys)⟩
      ⟨bs,rootInputs P a x,ys⟩ 204 5 := by
  rw [root_inputs]
  apply Framed.of_garbage
  intro tail
  refine ⟨P.g::P.label x::tail,?_⟩
  let t := P.label (twist a)::ys
  have hh := padRoot_ok P x bs tail (curveAux P a t)
  have he := ((hh.seq (save_ok P _ _ _ _)).seq (horner_ok P a x _ _ _)).seq
      (startRoot_ok P _ _ _ (twist a) ((quintic a).eval x))
  exact he.mono (by decide) le_rfl

theorem setPoint_ok (hp : 2 < p) (u : File) :
    let b := atRest (active a r u)
    Framed P setPoint ⟨b,[P.g,P.label x],ys⟩
      ⟨b,rootInputs P a (r*x),pointAux P a (r*x) ys⟩ (2000*(ell p+1)) 5 := by
  let y := r*x
  let s := pointAux P a y ys
  let t := P.label (twist a)::s
  let rest := word (twist a)::(RootCode.schedule p).reverse::u
  have h₀ := scale_ok P [] ys x hp r (params a++u)
  have h₁ := pointPrefix_ok P a y r [] ys hp u
  have h₂ := fromWord_ok P [P.label y] s hp (word r::dataWords a) (twist a)
    ((RootCode.schedule p).reverse::u)
  have h₃ := loadCoeffs_ok P a [P.label y] t hp [word r,p.bits,(ell p).bits] rest
  have h₄ := start_ok P a y (atRest (active a r u)) s
  have he := (((h₀.seq h₁).seq h₂).seq h₃).seq h₄
  simp only [load] at he
  apply he.mono
  · have := data_load hp a
    have := (word_bound r).trans_eq (order_length hp)
    have := length_bits (ell p)
    rw [order_length hp]
    omega
  · exact le_rfl

#print axioms setPoint_ok
end CDHDLog.Machine.Public.Labels
