import PointStart

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5.2. Insert the recovered ordinate into the hidden affine point and
initialize its projection accumulator. The output is the exact register
layout consumed by the CRT computation.
-/
noncomputable section
namespace CDHDLog.Machine.Public.Labels
open Bits Bits.Regs Explicit Hidden CantorCode Polynomial

def root : Fragment where
  width := 1
  emit _ j := [.root j]
  sized _ _ := rfl

def zeroFour := ((keepZero.seq keepZero).seq keepZero).seq keepZero
def place := (((((putAt 4).seq keepZero).seq (putAt 0)).seq zeroFour).seq (restoreMany 15))

variable {p : ℕ} [Fact p.Prime] (P : Presentation p)
    (a : Fin 4 → ZMod p) (J : Jacobian (quintic a)) (x y : ZMod p)
    (bs : Stacks) (ys : List P.G)

def pointBank :=
  [P.g,P.label (a 0),P.label (a 1),P.label (a 2),P.label (a 3),
   P.label (-x),P.g,P.label 0,P.label y,P.label 0,
   P.g,P.label 0,P.label 0,P.label 0,P.label 0]

theorem point_bank (hy : y^2 = (quintic a).eval x) :
    let := J.law
    handles P (pack a (affine _ x y hy) 0) = pointBank P a x y := by
  let := J.law
  dsimp only
  rw [handles_eq]
  simp [headFields,fields,affine,pointBank,coeff_sub,coeff_X,coeff_C,J.zeroU,J.zeroV,
    coeff_one,Implicit.one_label]

theorem place_ok (e : Fin 5 → ZMod p) (he : e 3 = y) :
    Framed P place ⟨bs,handles P e,pointAux P a x ys⟩ ⟨bs,pointBank P a x y,ys⟩ 122 0 := by
  subst y
  apply Framed.of_garbage
  intro tail
  let m := handles P e ++ tail
  refine ⟨m,?_⟩
  have hh : m[4]? = some (P.label (e 3)) := by
    simp [m,handles,List.ofFn_succ]
  have h₁ := putAt_ok P bs (P.label (e 3)) m (pointAux P a x ys) 4 hh
  have h₂ := keepZero_ok P bs ((List.ofFn fun i => P.label (e i))++tail)
    (P.label (e 3)::pointAux P a x ys)
  have h₃ := (h₁.seq h₂).seq (putAt_ok P bs P.g m _ 0 rfl)
  let t := (List.ofFn fun i => P.label (e i))++tail
  have h₄ := h₃.seq ((((keepZero_ok P bs t _).seq (keepZero_ok P bs t _)).seq
    (keepZero_ok P bs t _)).seq (keepZero_ok P bs t _))
  exact h₄.seq (restoreMany_ok P bs m ys (pointBank P a x (e 3)))

def ordinate (a : Fin 4 → ZMod p) (x : ZMod p) :=
  Implicit.root P (a 0) ((quintic a).eval x)

theorem root_place (hp : 2 < p)
    (hn : ¬IsSquare (Implicit.nonsquare (a 0)))
    (hv : (quintic a).eval x ≠ 0) (hs : IsSquare ((quintic a).eval x)) (u : File) :
    Framed P (root.seq place)
      ⟨Bank.registers p (reserve u) (RootCode.schedule p),rootInputs P a x,pointAux P a x ys⟩
      ⟨Bank.registers p (reserve u) [],pointBank P a x (ordinate P a x),ys⟩
      (RootCode.steps p+122) (RootCode.calls p) := by
  intro s i j h out T D ho tail
  have hi : s[i]? = some (.root (i+root.width)) := h.left.head
  have hr := h.right
  rw [root.sized] at hr
  rw [add_assoc]
  unfold rootInputs
  rw [extend_bank]
  apply Exec.root (ξ := Implicit.nonsquare (a 0)) (v := (quintic a).eval x) hi hp hn hv hs
  intro e _ he tail'
  have he' : e 3 = ordinate P a x := by
    unfold ordinate Implicit.root
    rw [← he,Equiv.symm_apply_apply]
  have hh := place_ok P a x (ordinate P a x) (Bank.registers p (reserve u) []) ys e he'
    s _ _ hr out T D ho tail'
  rw [zero_add,extend_bank] at hh
  exact hh

#print axioms root_place
end CDHDLog.Machine.Public.Labels
