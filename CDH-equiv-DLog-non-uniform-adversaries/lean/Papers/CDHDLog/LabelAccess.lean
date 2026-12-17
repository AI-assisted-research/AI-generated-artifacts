import EncodeLabel

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5. Static addressing and preservation of visible group registers by
schedule fragments. No scalar is inspected in the implementation.
-/
noncomputable section
namespace CDHDLog.Machine.Public.Labels
variable {p : ℕ} [Fact p.Prime] (P : Presentation p)
  (bs : Stacks) (x y : P.G) (s t : List P.G)
local instance : Group P.G := P.group

def lower := ((copy.seq save).seq multiply).seq restore

theorem upper_ok : Effect P plus ⟨bs,x::y::s,t⟩ ⟨bs,x*y::y::s,t⟩ 4 0 :=
  (((save_ok P bs x (y::s) t).seq (copy_ok P bs _ _ _)).seq
    (restore_ok P bs _ _ _)).seq (multiply_ok P bs _ _ _ _)

theorem lower_ok : Effect P lower ⟨bs,x::y::s,t⟩ ⟨bs,x::x*y::s,t⟩ 4 0 :=
  (((copy_ok P bs x (y::s) t).seq (save_ok P bs _ _ _)).seq
    (multiply_ok P bs _ _ _ _)).seq (restore_ok P bs _ _ _)

def swap := (((((((plus.seq save).seq invert).seq restore).seq lower).seq invert).seq plus).seq invert)

theorem swap_ok : Effect P swap ⟨bs,x::y::s,t⟩ ⟨bs,y::x::s,t⟩ 17 0 := by
  have hh := (((((((upper_ok P bs x y s t).seq (save_ok P bs _ _ _)).seq
    (invert_ok P bs _ _ _)).seq (restore_ok P bs _ _ _)).seq (lower_ok P bs _ _ _ _)).seq
    (invert_ok P bs _ _ _)).seq (upper_ok P bs _ _ _ _)).seq (invert_ok P bs _ _ _)
  simp only [mul_inv_cancel_right,mul_inv_rev,inv_mul_cancel_right,inv_inv] at hh
  exact hh

def duplicate : ℕ → Fragment
  | 0 => copy
  | n+1 => ((save.seq (duplicate n)).seq restore).seq swap

theorem duplicate_ok (n : ℕ) (h : s[n]? = some x) :
    Effect P (duplicate n) ⟨bs,s,t⟩ ⟨bs,x::s,t⟩ (1+19*n) 0 := by
  induction n generalizing s t with
  | zero =>
    cases s with
    | nil => simp at h
    | cons a s =>
      simp at h
      subst a
      exact copy_ok P bs x s t
  | succ n ih =>
    cases s with
    | nil => simp at h
    | cons a s =>
      have he := (((save_ok P bs a s t).seq (ih s _ h)).seq
        (restore_ok P bs _ _ _)).seq (swap_ok P bs _ _ _ _)
      exact he.mono (by omega) le_rfl

def putAt (n : ℕ) := (duplicate n).seq save

theorem putAt_ok (n : ℕ) (h : s[n]? = some x) :
    Effect P (putAt n) ⟨bs,s,t⟩ ⟨bs,s,x::t⟩ (2+19*n) 0 :=
  ((duplicate_ok P bs x s t n h).seq (save_ok P bs _ _ _)).mono (by omega) le_rfl

def restoreMany : ℕ → Fragment
  | 0 => Bits.pass 0
  | n+1 => restore.seq (restoreMany n)

theorem restoreMany_ok (u : List P.G) :
    Effect P (restoreMany u.length) ⟨bs,s,u.reverse++t⟩ ⟨bs,u++s,t⟩ (u.length+2) 0 := by
  induction u using List.reverseRecOn generalizing s with
  | nil => exact Bits.pass_ok _ _ p P _ _
  | append_singleton u a ih =>
    rw [List.reverse_append,List.reverse_singleton,List.singleton_append,List.cons_append,
      List.append_assoc,List.singleton_append,List.length_append,List.length_singleton]
    exact ((restore_ok P bs a s _).seq (ih _)).mono (by omega) le_rfl

#print axioms duplicate_ok
end CDHDLog.Machine.Public.Labels
