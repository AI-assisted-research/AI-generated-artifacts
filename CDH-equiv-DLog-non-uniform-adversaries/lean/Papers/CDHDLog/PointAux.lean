import LabelScale

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5.2. Prepare the visible prefix of the implicit divisor in reverse on
the auxiliary stack. The ordinate slot is filled after root extraction.
-/
noncomputable section
namespace CDHDLog.Machine.Public.Labels
open Bits Bits.Regs Explicit

def keepZero := initZero.seq save
def keepNeg := ((duplicate 1).seq invert).seq save
def pointPrefix := ((((putAt 0).seq (loadCoeffs 3)).seq keepNeg).seq (putAt 0)).seq keepZero
def padRoot := ((initZero.seq (duplicate 1)).seq (duplicate 3)).seq (duplicate 1)
def startRoot := (((restore.seq (duplicate 2)).seq initZero).seq swap)
def horner : Fragment where
  width := 1
  emit _ j := [.horner j]
  sized _ _ := rfl

variable {p : ℕ} [Fact p.Prime] (P : Presentation p)
    (a : Fin 4 → ZMod p) (x r : ZMod p)
    (bs : Stacks) (xs ys : List P.G)
local instance : Group P.G := P.group

theorem keepZero_ok :
    Effect P keepZero ⟨bs,P.g::xs,ys⟩ ⟨bs,P.g::xs,P.label 0::ys⟩ 5 0 :=
  (init_ok P bs xs ys).seq (save_ok P _ _ _ _)

theorem keepNeg_ok :
    Effect P keepNeg ⟨bs,P.g::P.label x::xs,ys⟩
      ⟨bs,P.g::P.label x::xs,P.label (-x)::ys⟩ 22 0 := by
  have hh := ((duplicate_ok P bs (P.label x) (P.g::P.label x::xs) ys 1 rfl).seq
    (invert_ok P _ _ _ _)).seq (save_ok P _ _ _ _)
  rw [Implicit.neg] at hh
  exact hh

def pointAux := P.label 0::P.g::P.label (-x)::curveAux P a (P.g::ys)
def active (u : File) := word r :: (params a ++ u)

theorem pointPrefix_ok (hp : 2 < p) (u : File) :
    let b := atRest (active a r u)
    Framed P pointPrefix ⟨b,P.g::P.label x::xs,ys⟩
      ⟨b,P.g::P.label x::xs,pointAux P a x ys⟩ (600*(ell p+1)) 0 := by
  let b := atRest (active a r u)
  have h₀ : Framed P (putAt 0) ⟨b,P.g::P.label x::xs,ys⟩ ⟨b,P.g::P.label x::xs,P.g::ys⟩ 2 0 :=
    Framed.of_effect (fun tail => putAt_ok P b P.g (P.g::P.label x::(xs++tail)) ys 0 rfl)
  let t := curveAux P a (P.g::ys)
  have h₁ := loadCoeffs_ok P a (P.label x::xs) (P.g::ys) hp
    [word r,p.bits,(ell p).bits] (word (twist a)::(RootCode.schedule p).reverse::u)
  have h₂ : Framed P keepNeg ⟨b,P.g::P.label x::xs,t⟩
      ⟨b,P.g::P.label x::xs,P.label (-x)::t⟩ 22 0 :=
    Framed.of_effect (fun tail => keepNeg_ok P x b (xs++tail) t)
  have h₃ : Framed P (putAt 0) ⟨b,P.g::P.label x::xs,P.label (-x)::t⟩
      ⟨b,P.g::P.label x::xs,P.g::P.label (-x)::t⟩ 2 0 :=
    Framed.of_effect (fun tail => putAt_ok P b P.g (P.g::P.label x::(xs++tail)) _ 0 rfl)
  have h₄ : Framed P keepZero ⟨b,P.g::P.label x::xs,P.g::P.label (-x)::t⟩
      ⟨b,P.g::P.label x::xs,pointAux P a x ys⟩ 5 0 :=
    Framed.of_effect (fun tail => keepZero_ok P b (P.label x::(xs++tail)) _)
  have he := (((h₀.seq h₁).seq h₂).seq h₃).seq h₄
  simp only [load] at he
  apply he.mono
  · have := (word_bound r).trans_eq (order_length hp)
    have := length_bits (ell p)
    rw [order_length hp]
    omega
  · exact le_rfl

theorem padRoot_ok :
    Effect P padRoot ⟨bs,P.g::P.label x::xs,ys⟩
      ⟨bs,P.g::P.label x::P.g::P.label 0::P.g::P.label x::xs,ys⟩ 106 0 := by
  have he := (((init_ok P bs (P.label x::xs) ys).seq
    (duplicate_ok P bs P.g _ _ 1 rfl)).seq
    (duplicate_ok P bs (P.label x) _ _ 3 rfl)).seq (duplicate_ok P bs P.g _ _ 1 rfl)
  exact he.mono (by decide) le_rfl

theorem startRoot_ok (u v : ZMod p) :
    Effect P startRoot ⟨bs,P.label v::P.g::P.label 0::xs,P.label u::ys⟩
      ⟨bs,P.g::P.label 0::P.label u::P.label v::P.g::P.label 0::xs,ys⟩ 61 0 := by
  exact (((restore_ok P bs (P.label u) (P.label v::P.g::P.label 0::xs) ys).seq
    (duplicate_ok P bs P.g _ _ 2 rfl)).seq (init_ok P _ _ _)).seq (swap_ok P _ _ _ _ _)

theorem horner_ok :
    Effect P horner ⟨bs,P.label x::xs,P.g::curveAux P a ys⟩
      ⟨bs,P.label ((quintic a).eval x)::xs,ys⟩ 18 5 := by
  intro s i j hs out T D he
  have hg := Implicit.one_label P
  have hr := Exec.horner (P := P) (s := s) (a := a) (x := x) (r := 1)
    (bits := bs) (xs := xs) (ys := ys) (t := T) (d := D) (out := out) hs.head
  rw [one_mul,coeffs,hg] at hr
  exact hr he

#print axioms pointPrefix_ok
end CDHDLog.Machine.Public.Labels
