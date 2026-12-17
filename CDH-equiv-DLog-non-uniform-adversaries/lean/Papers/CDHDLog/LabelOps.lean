import EffectLoop

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5. Basic group operations as source fragments, with all bit words
framed through and no oracle queries. Include a non-consuming equality
branch and a four-instruction discard.
-/
noncomputable section
namespace CDHDLog.Machine.Public.Labels
open scoped Classical

def op (b : ℕ → Basic) : Fragment where
  width := 1
  emit _ j := [.basic (b j)]
  sized _ _ := rfl

def copy := op Basic.copy
def save := op Basic.save
def restore := op Basic.restore
def invert := op Basic.invert
def multiply := op Basic.multiply
def discard := ((copy.seq invert).seq multiply).seq multiply

variable {p : ℕ} [Fact p.Prime] (P : Presentation p)
  (bs : Stacks) (x y : P.G) (s t : List P.G)
local instance : Group P.G := P.group

theorem copy_ok : Effect P copy ⟨bs,x::s,t⟩ ⟨bs,x::x::s,t⟩ 1 0 := by
  intro l i j h out T D he
  rw [zero_add]
  exact .basic h.head rfl he

theorem save_ok : Effect P save ⟨bs,x::s,t⟩ ⟨bs,s,x::t⟩ 1 0 := by
  intro l i j h out T D he
  rw [zero_add]
  exact .basic h.head rfl he

theorem restore_ok : Effect P restore ⟨bs,s,x::t⟩ ⟨bs,x::s,t⟩ 1 0 := by
  intro l i j h out T D he
  rw [zero_add]
  exact .basic h.head rfl he

theorem invert_ok : Effect P invert ⟨bs,x::s,t⟩ ⟨bs,x⁻¹::s,t⟩ 1 0 := by
  intro l i j h out T D he
  rw [zero_add]
  exact .basic h.head rfl he

theorem multiply_ok : Effect P multiply ⟨bs,x::y::s,t⟩ ⟨bs,x*y::s,t⟩ 1 0 := by
  intro l i j h out T D he
  rw [zero_add]
  exact .basic h.head rfl he

theorem discard_ok : Effect P discard ⟨bs,x::y::s,t⟩ ⟨bs,y::s,t⟩ 4 0 := by
  have hh := (((copy_ok P bs x (y::s) t).seq (invert_ok P bs x _ _)).seq
    (multiply_ok P bs x⁻¹ x _ _)).seq (multiply_ok P bs (x⁻¹*x) y _ _)
  rw [inv_mul_cancel,one_mul] at hh
  exact hh

def equal (yes no : Fragment) : Fragment where
  width := yes.width+no.width+1
  emit i j := .basic (.equal (i+1) (i+1+yes.width)) ::
    (yes.emit (i+1) j ++ no.emit (i+1+yes.width) j)
  sized _ _ := by simp only [List.length_cons,List.length_append,Fragment.sized]

theorem equal_ok {yes no : Fragment} {z : Frame P.G} {T D : ℕ}
    (h : Effect P (if x=y then yes else no) ⟨bs,x::y::s,t⟩ z T D) :
    Effect P (equal yes no) ⟨bs,x::y::s,t⟩ z (1+T) D := by
  intro l i j hs out T' D' he
  rw [add_assoc]
  split_ifs at h with hc
  · have hh := h l _ _ hs.tail.left out T' D' he
    refine .basic hs.head ?_ hh
    simp [basicStep,Basic.emit,step,Frame.atPc,hc]
  · have hr := hs.tail.right
    rw [Fragment.sized] at hr
    have hh := h l _ _ hr out T' D' he
    refine .basic hs.head ?_ hh
    simp [basicStep,Basic.emit,step,Frame.atPc,hc]

#print axioms equal_ok
end CDHDLog.Machine.Public.Labels
