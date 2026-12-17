import WordStack

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5. Static addressing on two stacks of variable-length bit words. Moving
a register costs time linear in its encoded length and no CDH.
-/
noncomputable section
namespace CDHDLog.Machine.Public.Bits.Regs

abbrev Word := List Bool
abbrev File := List Word

def encode : File → Word
  | [] => []
  | a::r => store a (encode r)

def load : File → ℕ
  | [] => 0
  | a::r => 6*a.length+5+load r

def atRest (r : File) := words [] [] [] (encode r)


theorem read0 (a x y : Word) (r : File) :
    BitEffect (pop 3 0) (words [] x y (encode (a::r))) (words a x y (encode r))
      (3*a.length+3) := by
  have hh := pop_ok (i := 3) (j := 0) (by decide) (words [] x y []) a (encode r) []
  rw [pair,set3,set0,pair,set3,set0,List.append_nil] at hh
  exact hh

theorem read1 (a x y : Word) (r : File) :
    BitEffect (pop 3 1) (words x [] y (encode (a::r))) (words x a y (encode r))
      (3*a.length+3) := by
  have hh := pop_ok (i := 3) (j := 1) (by decide) (words x [] y []) a (encode r) []
  rw [pair,set3,set1,pair,set3,set1,List.append_nil] at hh
  exact hh

theorem write0 (a x y : Word) (r : File) :
    BitEffect (push 0 3) (words a x y (encode r)) (words [] x y (encode (a::r)))
      (3*a.length+2) := by
  have hh := push_ok (i := 0) (j := 3) (by decide) (words [] x y []) a (encode r)
  rw [pair,set0,set3,pair,set0,set3] at hh
  exact hh

theorem write1 (a x y : Word) (r : File) :
    BitEffect (push 1 3) (words x a y (encode r)) (words x [] y (encode (a::r)))
      (3*a.length+2) := by
  have hh := push_ok (i := 1) (j := 3) (by decide) (words x [] y []) a (encode r)
  rw [pair,set1,set3,pair,set1,set3] at hh
  exact hh

def left : ℕ → Fragment
  | 0 => pass 0
  | n+1 => ((pop 3 0).seq (push 0 2)).seq (left n)

def right : ℕ → Fragment
  | 0 => pass 0
  | n+1 => ((pop 2 0).seq (push 0 3)).seq (right n)

theorem left_ok (u v r : File) (b : Word) :
    BitEffect (left u.length) (words [] b (encode v) (encode (u++r)))
      (words [] b (encode (u.reverse++v)) (encode r)) (load u + 2) := by
  induction u generalizing v with
  | nil => exact pass_ok _ _
  | cons a u ih =>
    have hw := push_ok (i := 0) (j := 2) (by decide) (words [] b [] (encode (u++r))) a (encode v)
    rw [pair,set0,set2,pair,set0,set2] at hw
    have hr := ((read0 a b (encode v) (u++r)).seq hw).seq (ih (a::v))
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,load]
    exact hr.mono (by omega)

theorem right_ok (u v r : File) (b : Word) :
    BitEffect (right u.length) (words [] b (encode (u++v)) (encode r))
      (words [] b (encode v) (encode (u.reverse++r))) (load u + 2) := by
  induction u generalizing r with
  | nil => exact pass_ok _ _
  | cons a u ih =>
    have hw := pop_ok (i := 2) (j := 0) (by decide) (words [] b [] (encode r)) a (encode (u++v)) []
    rw [pair,set2,set0,pair,set2,set0,List.append_nil] at hw
    have hr := (hw.seq (write0 a b (encode (u++v)) r)).seq (ih (a::r))
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,load]
    exact hr.mono (by omega)

theorem load_append (v u : File) : load (v++u) = load v + load u := by
  induction v <;> simp [load, *,add_assoc]

theorem load_reverse (u : File) : load u.reverse = load u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [List.reverse_cons,load_append,ih,load,load,load]
    omega

def add := (((pop 3 0).seq (pop 3 1)).seq Adder.add).seq (push 1 3)

theorem add_ok (m n : ℕ) (u : File) :
    BitEffect add (atRest (m.bits::n.bits::u)) (atRest ((m+n).bits::u))
      (13*m.bits.length + 10*n.bits.length + 19) := by
  have h := (((read0 m.bits [] [] (n.bits::u)).seq (read1 n.bits _ _ u)).seq
    (Adder.add_ok m n (encode u))).seq (write1 (m+n).bits [] [] u)
  exact h.mono (by have := Adder.add_length m n; omega)

#print axioms add_ok
#print axioms left_ok
end CDHDLog.Machine.Public.Bits.Regs
