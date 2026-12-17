import Access

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5. Move a variable-length counter past a fixed register bank, bring
it back, and discard obsolete input registers below an output frame.
-/
noncomputable section
namespace CDHDLog.Machine.Public.Bits.Regs

def bury (n : ℕ) := (((pop 3 1).seq (left n)).seq (push 1 3)).seq (right n)
def expose (n : ℕ) := (((left n).seq (pop 3 1)).seq (right n)).seq (push 1 3)

theorem bury_ok (u : File) (a : Word) (r : File) :
    BitEffect (bury u.length) (atRest (a::(u++r))) (atRest (u++a::r))
      (2*load u+6*a.length+9) := by
  have hl := left_ok u [] r a
  rw [List.append_nil] at hl
  have hr := right_ok u.reverse [] (a::r) []
  rw [List.append_nil,List.reverse_reverse,List.length_reverse,load_reverse] at hr
  have he := (((read1 a [] [] _).seq hl).seq (write1 a _ _ _)).seq hr
  exact he.mono (by omega)

theorem expose_ok (u : File) (a : Word) (r : File) :
    BitEffect (expose u.length) (atRest (u++a::r)) (atRest (a::(u++r)))
      (2*load u+6*a.length+9) := by
  have hl := left_ok u [] (a::r) []
  rw [List.append_nil] at hl
  have hr := right_ok u.reverse [] r a
  rw [List.append_nil,List.reverse_reverse,List.length_reverse,load_reverse] at hr
  have he := ((hl.seq (read1 a [] _ r)).seq hr).seq (write1 a [] [] _)
  exact he.mono (by omega)

def remove : ℕ → Fragment
  | 0 => pass 0
  | n+1 => erase.seq (remove n)

theorem remove_ok (u r : File) (a : Word) :
    BitEffect (remove u.length) (words [] [] a (encode (u++r))) (words [] [] a (encode r))
      (load u + 2) := by
  induction u with
  | nil => exact pass_ok _ _
  | cons b u ih =>
    rw [load]
    exact ((erase_ok b [] a (u++r)).seq ih).mono (by omega)

def cut (m n : ℕ) := ((left m).seq (remove n)).seq (right m)

theorem cut_ok (u v r : File) :
    BitEffect (cut u.length v.length) (atRest (u++(v++r))) (atRest (u++r))
      (2*load u+load v+6) := by
  have hl := left_ok u [] (v++r) []
  rw [List.append_nil] at hl
  have hr := right_ok u.reverse [] r []
  rw [List.append_nil,List.reverse_reverse,List.length_reverse,load_reverse] at hr
  exact ((hl.seq (remove_ok v r _)).seq hr).mono (by omega)

#print axioms cut_ok
end CDHDLog.Machine.Public.Bits.Regs
