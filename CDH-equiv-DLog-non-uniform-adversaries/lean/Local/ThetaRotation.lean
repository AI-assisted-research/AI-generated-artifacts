import ThetaHalf

/-! The orthogonal Hadamard involution on four copies of the plane. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

abbrev Quad := Block Plane

def quad (x y z w : Plane) : Quad := ((x,y),(z,w))
def diag (u : Plane) := quad u u u u
def first (u : Plane) := quad u 0 0 0
def total (X : Quad) := X.1.1 + X.1.2 + X.2.1 + X.2.2
def turn (X : Quad) : Quad :=
  let x := X.1.1
  let y := X.1.2
  let z := X.2.1
  let w := X.2.2
  quad (half (x+y+z+w)) (half (x+y-z-w)) (half (x-y+z-w)) (half (x-y-z+w))

def tensor (f : Plane → ℂ) (X : Quad) := f X.1.1 * f X.1.2 * f X.2.1 * f X.2.2

@[simp] theorem quad_add (x y z w i j k l : Plane) :
    quad x y z w + quad i j k l = quad (x+i) (y+j) (z+k) (w+l) := rfl
@[simp] theorem diag_add (x y : Plane) : diag (x+y) = diag x + diag y := rfl
@[simp] theorem first_add (x y : Plane) : first (x+y) = first x + first y := by
  simp [first]
@[simp] theorem diag_zero : diag 0 = 0 := rfl
@[simp] theorem first_zero : first 0 = 0 := rfl
theorem turn_quad (x y z w : Plane) :
    turn (quad x y z w) =
    quad (half (x+y+z+w)) (half (x+y-z-w)) (half (x-y+z-w)) (half (x-y-z+w)) := rfl
theorem tensor_quad (f : Plane → ℂ) (x y z w : Plane) :
    tensor f (quad x y z w) = f x * f y * f z * f w := rfl

theorem quad_ext {x y z w i j k l : Plane} (h : x = i) (h' : y = j)
    (h'' : z = k) (h''' : w = l) : quad x y z w = quad i j k l := by
  rw [h,h',h'',h''']

@[simp] theorem turn_invol (X : Quad) : turn (turn X) = X := by
  change turn (turn (quad _ _ _ _)) = quad X.1.1 X.1.2 X.2.1 X.2.2
  rw [turn_quad,turn_quad]; apply quad_ext <;> unfold half <;> module

@[simp] theorem turn_add (X Y : Quad) : turn (X+Y) = turn X + turn Y := by
  simp only [turn,Prod.fst_add,Prod.snd_add,quad_add]
  apply quad_ext <;> unfold half <;> module

theorem turn_total (X : Quad) : total (turn X) = X.1.1 + X.1.1 := by
  unfold total turn quad half; dsimp; module

theorem turn_first (x : Plane) : turn (first x) = diag (half x) := by
  simp [first,turn_quad,diag]

theorem turn_diag (x : Plane) : turn (diag (half x)) = first x := by
  rw [← turn_first,turn_invol]

theorem turn_pair (x y : Plane) : turn (quad x x y y) = quad (x+y) (x-y) 0 0 := by
  rw [turn_quad]; apply quad_ext <;> unfold half <;> module

theorem turn_four (x : Plane) : turn (diag x) = first (x+x) := by
  rw [diag,turn_pair,sub_self]; rfl

theorem turn_swap₁ (x y z w : Plane) :
    turn (quad y x w z) =
    let Y := turn (quad x y z w)
    quad Y.1.1 Y.1.2 (-Y.2.1) (-Y.2.2) := by
  dsimp only [turn_quad]
  apply quad_ext <;> dsimp only [quad,half] <;> module

theorem turn_swap₂ (x y z w : Plane) :
    turn (quad z w x y) =
    let Y := turn (quad x y z w)
    quad Y.1.1 (-Y.1.2) Y.2.1 (-Y.2.2) := by
  dsimp only [turn_quad]
  apply quad_ext <;> dsimp only [quad,half] <;> module

theorem turn_split (x y z w : Plane) :
    turn (quad x y z w) = turn (quad 0 y z w) + diag (half x) := by
  rw [← turn_first,← turn_add]
  simp [first]

#print axioms turn_invol
end CDHDLog.HyperII.Series
