import StackFlow

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5. Public stack transfer, map and reversal. The two unused bit stacks
and both group stacks are preserved.
-/
noncomputable section
namespace CDHDLog.Machine.Public.Bits

def pair (x : Stacks) (i j : Tape) (a b : List Bool) :=
  Function.update (Function.update x i a) j b

variable {i j : Tape} (h : i ≠ j) (x : Stacks) (a b : List Bool)
include h

theorem first : pair x i j a b i = a := by simp [pair,h]

theorem setFirst (l : List Bool) :
    Function.update (pair x i j a b) i l = pair x i j l b := by
  funext k
  by_cases hk : k = i
  · subst k; simp [pair,h]
  · by_cases hj : k = j <;> simp [pair,hk,hj,Ne.symm h]

theorem swapped : pair x i j a b = pair x j i b a := by
  funext k
  by_cases hk : k = i
  · subst k; simp [pair,h]
  · by_cases hj : k = j <;> simp [pair,hk,hj,Ne.symm h]

omit h in
theorem second (i j : Tape) : pair x i j a b j = b := by simp [pair]

omit h in
theorem setSecond (i j : Tape) (l : List Bool) :
    Function.update (pair x i j a b) j l = pair x i j a l := by simp [pair]

theorem push_left (v : Bool) :
    BitEffect (write i v) (pair x i j a b) (pair x i j (v::a) b) 1 := by
  have hw := write_ok i v (pair x i j a b)
  rw [first h,setFirst h] at hw
  exact hw

omit h in
theorem push_right (i j : Tape) (v : Bool) :
    BitEffect (write j v) (pair x i j a b) (pair x i j a (v::b)) 1 := by
  have hw := write_ok j v (pair x i j a b)
  rw [second,setSecond] at hw
  exact hw

def pass (i : Tape) := branch i (fun _ => false) (write i)

omit h in
theorem pass_ok (i : Tape) : BitEffect (pass i) x x 2 := by
  cases h' : x i with
  | nil => exact (empty h').mono (by decide)
  | cons v l =>
    have hw := write_ok i v (Function.update x i l)
    rw [Function.update_self,Function.update_idem,← h',Function.update_eq_self] at hw
    exact exit h' rfl hw

def move (i j : Tape) (f : Bool → Bool := id) :=
  branch i (fun _ => true) (fun v => write j (f v))

theorem move_ok (f : Bool → Bool) :
    BitEffect (move i j f) (pair x i j a b) (pair x i j [] (a.reverse.map f ++ b))
      (2*a.length+1) := by
  induction a generalizing b with
  | nil => exact empty (first h x [] b)
  | cons v a ih =>
    rw [List.reverse_cons,List.map_append,List.map_singleton,List.append_assoc,
      List.singleton_append,List.length_cons,show 2*(a.length+1)+1 = 1+(1+(2*a.length+1)) by omega]
    apply repeat_step (first h x (v::a) b) rfl _ (ih (f v :: b))
    rw [setFirst h]
    exact push_right x a b i j _

theorem reverse_into :
    BitEffect (move i j) (pair x i j a b) (pair x i j [] (a.reverse ++ b)) (2*a.length+1) := by
  simpa using move_ok h x a b id

theorem reverse_back :
    BitEffect (move j i) (pair x i j a b) (pair x i j (b.reverse ++ a) []) (2*b.length+1) := by
  rw [swapped h,swapped h x (b.reverse ++ a)]
  exact reverse_into (Ne.symm h) x b a

#print axioms move_ok
end CDHDLog.Machine.Public.Bits
