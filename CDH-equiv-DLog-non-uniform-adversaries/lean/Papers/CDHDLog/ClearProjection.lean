import CompareClass

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5.2. Restore the zero accumulator after scanning one prime. The original
hidden divisor remains available for the next projection.
-/
noncomputable section
namespace CDHDLog.Machine.Public
open Bits Bits.Regs CantorCode Polynomial
variable {p : ℕ} [Fact p.Prime] (P : Presentation p)

theorem Framed.of_garbage {f : Fragment} {x y : Frame P.G} {t d : ℕ}
    (h : ∀ tail, ∃ tail', Effect P f (x.extend tail) (y.extend tail') t d) :
    Framed P f x y t d := by
  intro s i j hs out T D he tail
  obtain ⟨tail',hh⟩ := h tail
  exact hh s i j hs out T D (he tail')

namespace Labels
def clone (d : ℕ) : ℕ → Fragment
  | 0 => pass 0
  | n+1 => (duplicate d).seq (clone d n)

theorem clone_ok (bs : Stacks) (u v xs ys : List P.G) (d : ℕ)
    (hd : d+1 = v.length+u.length) :
    Effect P (clone d u.length)
      ⟨bs,v++(u++xs),ys⟩ ⟨bs,u++(v++(u++xs)),ys⟩
      (u.length*(1+19*d)+2) 0 := by
  induction u using List.reverseRecOn generalizing v xs with
  | nil => simp only [List.nil_append,List.length_nil,zero_mul,zero_add]; exact pass_ok _ _ p P _ _
  | append_singleton u a ih =>
    rw [List.length_append,List.length_singleton] at hd
    have hh := ih (a::v) (a::xs) (by rw [List.length_cons]; omega)
    have hget : (v++(u++a::xs))[d]? = some a := by
      rw [← List.append_assoc,List.getElem?_append_right (by rw [List.length_append]; omega),
        List.length_append,show d-(v.length+u.length)=0 by omega]
      rfl
    have he := (duplicate_ok P bs a _ ys d hget).seq hh
    simp only [List.length_append,List.length_singleton,List.append_assoc,List.singleton_append]
    apply he.mono
    · nlinarith
    · exact le_rfl

def zeros := (((initZero.seq copy).seq copy).seq copy).seq (duplicate 4)

theorem zeros_ok (bs : Stacks) (xs ys : List P.G) :
    let z := P.label 0
    Effect P zeros ⟨bs,P.g::xs,ys⟩ ⟨bs,P.g::z::z::z::z::P.g::xs,ys⟩ 84 0 := by
  have hh := (((init_ok P bs xs ys).seq (copy_ok P bs _ _ _)).seq
    (copy_ok P bs _ _ _)).seq (copy_ok P bs _ _ _)
  exact hh.seq (duplicate_ok P bs P.g _ _ 4 rfl)

end Labels
namespace Hidden

def resetFrame := Labels.zeros.seq (Labels.clone 14 10)

theorem reset_ok (a : Fin 4 → ZMod p) (J : Jacobian (quintic a))
    (x y : Reduced (quintic a)) (r : File) (ys : List P.G) :
    let := J.law
    Framed P resetFrame ⟨atRest r,handles P (pack a x y),ys⟩
      ⟨atRest r,handles P (pack a x 0),ys⟩ 2756 0 := by
  let := J.law
  let u := P.g :: (headFields a x).map P.label
  let v := [P.g,P.label 0,P.label 0,P.label 0,P.label 0]
  have hu : u.length = 10 := by simp [u,headFields,fields]
  have hv : v.length = 5 := rfl
  have h₀ : handles P (pack a x 0) = u ++ v := by
    rw [handles_eq]
    simp [fields,J.zeroU,J.zeroV,coeff_one,Implicit.one_label,u,v]
  have h₁ : handles P (pack a x y) = u ++ (fields y).map P.label := by rw [handles_eq]; rfl
  dsimp only
  rw [h₀,h₁]
  apply Framed.of_garbage
  intro tail
  let rest := (fields y).map P.label ++ tail
  refine ⟨u++rest,?_⟩
  have hh := Labels.clone_ok P (atRest r) u v rest ys 14 (by omega)
  rw [hu] at hh
  simp only [Frame.extend,List.append_assoc]
  exact (Labels.zeros_ok P (atRest r) ((headFields a x).map P.label ++ rest) ys).seq hh

#print axioms reset_ok
end Hidden
end CDHDLog.Machine.Public
