import HiddenTapes

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5.2. A hidden scalar projection invoked from public registers. Its cost
includes tape preparation and restoration of all live public words.
-/
noncomputable section
namespace CDHDLog.Machine.Public.Hidden
open Bits Bits.Regs CantorCode

def project : Fragment where
  width := 1
  emit _ j := [.project j]
  sized _ _ := rfl

def projection := (prepare.seq project).seq finish

variable {p n : ℕ} [Fact p.Prime] (P : Presentation p)

def handles (e : Fin n → ZMod p) := P.g :: List.ofFn (fun j => P.label (e j))

omit [Fact p.Prime] in
theorem extend_bank (e : Fin n → ZMod p) (xs ys : List P.G) (r : File) (bs : Word) :
    (Frame.extend ⟨Bank.registers p (reserve r) bs, handles P e,ys⟩ xs) =
      bank P e xs ys (reserve r) bs := rfl

variable (a : Fin 4 → ZMod p) (J : Jacobian (quintic a)) (x : Reduced (quintic a))

theorem project_ok (hp : 2 < p) (k : ℕ) (r : File) (ys : List P.G) :
    let := J.law
    Framed P project
      ⟨Bank.registers p (reserve r) k.bits.reverse,handles P (pack a x 0),ys⟩
      ⟨Bank.registers p (reserve r) [],handles P (pack a x (k • x)),ys⟩
      (k.bits.length * (digitBound*ell p+2)+1) (k.bits.length * (digitBound*ell p)) := by
  let := J.law
  dsimp only
  intro s i j hs out T D he tail
  rw [extend_bank]
  exact .project J hs.head hp he

def time (p k : ℕ) (r : File) :=
  k.bits.length * (digitBound*ell p+7) + 8*(p-2).bits.length + 4*load r + 12

theorem projection_ok (hp : 2 < p) (k : ℕ) (r : File) (ys : List P.G) :
    let := J.law
    Framed P projection
      ⟨atRest (k.bits::(p-2).bits::r),handles P (pack a x 0),ys⟩
      ⟨atRest r,handles P (pack a x (k • x)),ys⟩
      (time p k r) (k.bits.length * (digitBound*ell p)) := by
  let := J.law
  have hh := prepare_ok k.bits.reverse p r
  rw [List.reverse_reverse,List.length_reverse] at hh
  have he := ((Framed.bit hh _ _).seq (project_ok P a J x hp k r ys)).seq
    (Framed.bit (finish_ok p r) _ _)
  apply he.mono
  · unfold time
    nlinarith [length_encode r]
  · omega

#print axioms projection_ok
end CDHDLog.Machine.Public.Hidden
