import Addition

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5. Variable length public registers on a single bit tape. Each bit is
prefixed with true and a word ends at false. Reading a word reverses
the stored order, restoring its original binary convention.
-/
noncomputable section
namespace CDHDLog.Machine.Public.Bits

def tagged (a : List Bool) := a.flatMap fun b => [true,b]
def store (a r : List Bool) := tagged a.reverse ++ false :: r

def putBits (i j : Tape) :=
  branch i (fun _ => true) fun b => (write j b).seq (write j true)
def push (i j : Tape) := (write j false).seq (putBits i j)

def pop (i j : Tape) :=
  branch i id (fun b => if b then branch i (fun _ => false) (write j) else pass j)

variable {i j : Tape} (h : i ≠ j) (x : Stacks)
include h

theorem put_bits (a b : List Bool) :
    BitEffect (putBits i j) (pair x i j a b) (pair x i j [] (tagged a.reverse ++ b))
      (3*a.length+1) := by
  induction a generalizing b with
  | nil => exact empty (first h x [] b)
  | cons v a ih =>
    have he : tagged (v::a).reverse ++ b = tagged a.reverse ++ true :: v :: b := by
      simp [tagged]
    rw [he,List.length_cons,show 3*(a.length+1)+1 = 1+(2+(3*a.length+1)) by omega]
    apply repeat_step (first h x (v::a) b) rfl _ (ih _)
    rw [setFirst h]
    exact (push_right x a b i j v).seq (push_right x a _ i j true)

theorem push_ok (a b : List Bool) :
    BitEffect (push i j) (pair x i j a b) (pair x i j [] (store a b)) (3*a.length+2) :=
  ((push_right x a b i j false).seq (put_bits h x a _)).mono (by omega)

theorem take_bits (a b c : List Bool) :
    BitEffect (pop i j) (pair x i j (tagged a ++ false :: b) c) (pair x i j b (a.reverse ++ c))
      (3*a.length+3) := by
  induction a generalizing c with
  | nil =>
    apply exit (first h x (false :: b) c) rfl (t := 2)
    rw [setFirst h]
    exact pass_ok _ _
  | cons v a ih =>
    have he : tagged (v::a) ++ false :: b = true :: v :: (tagged a ++ false :: b) := by
      simp [tagged]
    rw [he,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 3*(a.length+1)+3 = 1+(2+(3*a.length+3)) by omega]
    apply repeat_step (first h x _ c) rfl _ (ih (v::c))
    rw [setFirst h]
    simp only [ite_true]
    apply exit (first h x _ c) rfl (t := 1)
    rw [setFirst h]
    exact push_right x _ _ _ _ _

theorem pop_ok (a b c : List Bool) :
    BitEffect (pop i j) (pair x i j (store a b) c) (pair x i j b (a ++ c)) (3*a.length+3) := by
  simpa only [List.reverse_reverse,List.length_reverse,store] using take_bits h x a.reverse b c

#print axioms pop_ok
end CDHDLog.Machine.Public.Bits
