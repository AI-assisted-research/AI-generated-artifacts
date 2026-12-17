import Registers

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5. Copy, discard and replacement of a register at an arbitrary fixed
depth. Everything below the accessed register is framed through.
-/
noncomputable section
namespace CDHDLog.Machine.Public.Bits.Regs

def mirror := branch 0 (fun _ => true) fun b =>
  ((write 1 b).seq (write 3 b)).seq (write 3 true)

theorem mirror_ok (a b c d : Word) :
    BitEffect mirror (words a b c d) (words [] (a.reverse++b) c (tagged a.reverse ++ d))
      (4*a.length+1) := by
  induction a generalizing b d with
  | nil => exact empty rfl
  | cons v a ih =>
    have h₁ := write_ok 1 v (words a b c d)
    rw [set1] at h₁
    have h₂ := write_ok 3 v (words a (v::b) c d)
    rw [set3] at h₂
    have h₃ := write_ok 3 true (words a (v::b) c (v::d))
    rw [set3] at h₃
    have he : tagged (v::a).reverse ++ d = tagged a.reverse ++ true :: v :: d := by
      simp [tagged]
    rw [he,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 4*(a.length+1)+1 = 1+(3+(4*a.length+1)) by omega]
    apply repeat_step (bit := v) (tail := a) (t := 3) rfl rfl _ (ih _ _)
    rw [set0]
    exact (h₁.seq h₂).seq h₃

def copyTop := ((pop 3 0).seq (write 3 false)).seq mirror

theorem copy_top (a b : Word) (r : File) :
    BitEffect copyTop (words [] [] b (encode (a::r))) (words [] a.reverse b (encode (a::r)))
      (7*a.length+5) := by
  have hw := write_ok 3 false (words a [] b (encode r))
  rw [set3] at hw
  have he := mirror_ok a [] b (false::encode r)
  rw [List.append_nil] at he
  exact (((read0 a [] b r).seq hw).seq he).mono (by omega)

def pick (k : ℕ) := ((((left k).seq copyTop).seq (right k)).seq (move 1 0)).seq (push 0 3)

theorem pick_ok (u : File) (a : Word) (r : File) :
    BitEffect (pick u.length) (atRest (u++a::r)) (atRest (a::(u++a::r)))
      (2*load u+12*a.length+12) := by
  have hl := left_ok u [] (a::r) []
  rw [List.append_nil] at hl
  have hr := right_ok u.reverse [] (a::r) a.reverse
  rw [List.append_nil,List.reverse_reverse,List.length_reverse,load_reverse] at hr
  have hm := reverse_into (i := 1) (j := 0) (by decide)
    (words [] [] [] (encode (u++a::r))) a.reverse []
  rw [pair,set1,set0,pair,set1,set0,List.reverse_reverse,List.append_nil,List.length_reverse] at hm
  have he := (((hl.seq (copy_top a _ r)).seq hr).seq hm).seq (write0 a [] [] _)
  exact he.mono (by omega)

def clear := branch 0 (fun _ => true) fun _ => pass 0

theorem clear_ok (a b c d : Word) :
    BitEffect clear (words a b c d) (words [] b c d) (3*a.length+1) := by
  induction a with
  | nil => exact empty rfl
  | cons v a ih =>
    rw [List.length_cons,show 3*(a.length+1)+1 = 1+(2+(3*a.length+1)) by omega]
    apply repeat_step (bit := v) (tail := a) (t := 2) rfl rfl _ ih
    rw [set0]
    exact pass_ok _ _

def erase := (pop 3 0).seq clear

theorem erase_ok (a b c : Word) (r : File) :
    BitEffect erase (words [] b c (encode (a::r))) (words [] b c (encode r)) (6*a.length+4) :=
  ((read0 a b c r).seq (clear_ok a b c _)).mono (by omega)

def replace (k : ℕ) := ((((pop 3 1).seq (left k)).seq erase).seq (push 1 3)).seq (right k)

theorem replace_ok (u : File) (a b : Word) (r : File) :
    BitEffect (replace u.length) (atRest (b::(u++a::r))) (atRest (u++b::r))
      (2*load u+6*a.length+6*b.length+13) := by
  have hl := left_ok u [] (a::r) b
  rw [List.append_nil] at hl
  have hr := right_ok u.reverse [] (b::r) []
  rw [List.append_nil,List.reverse_reverse,List.length_reverse,load_reverse] at hr
  have he := ((((read1 b [] [] _).seq hl).seq (erase_ok a _ _ r)).seq (write1 b _ _ _)).seq hr
  exact he.mono (by omega)

#print axioms pick_ok
#print axioms replace_ok
end CDHDLog.Machine.Public.Bits.Regs
