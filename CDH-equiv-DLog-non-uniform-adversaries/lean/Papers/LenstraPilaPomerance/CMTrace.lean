import CMMatrix

/-! The symmetric form obtained by multiplying the first argument of
the alternating form by ι. Over the reals it is a sum of the two norms
of the conjugate pairs, each counted twice. -/
noncomputable section
namespace CDHDLog.HyperII.Lattice
open Matrix
variable {R : Type} [CommRing R]

def gram (q a b : R) : Matrix (Fin 4) (Fin 4) R :=
  !![4,2*a,a,a^2-2*b;
    2*a,2*(a^2-2*b),a^2-2*b,a^3-3*a*b;
    a,a^2-2*b,4*q,2*q*a;
    a^2-2*b,a^3-3*a*b,2*q*a,2*q*(a^2-2*b)]

set_option maxHeartbeats 1300000 in
theorem trace_matrix (p : ℕ) (a b : ℤ) :
    (positiveElement (F p a b) (V p a b) a)ᵀ * L a = gram (p:ℤ) a b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [F,V,L,gram,positiveElement,mul_apply,Fin.sum_univ_succ,vecMul,dotProduct,Matrix.intCast_apply] <;> ring

theorem cast_gram (p : ℕ) (a b : ℤ) :
    (gram (p:ℤ) a b).map (Int.cast : ℤ → ℝ) = gram (p:ℝ) (a:ℝ) (b:ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gram]

theorem symmetric (p : ℕ) (a b : ℤ) : (gram (p:ℤ) a b)ᵀ = gram (p:ℤ) a b := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

def traceTerm (q t : ℝ) (z : Fin 4 → ℝ) :=
  let r := z 0+t*z 1
  let s := z 2+t*z 3
  2*r^2 + 2*t*r*s + 2*q*s^2

theorem trace_formula (q t s : ℝ) (z : Fin 4 → ℝ) :
    z ⬝ᵥ (gram q (t+s) (t*s) *ᵥ z) = traceTerm q t z + traceTerm q s z := by
  simp [mulVec,dotProduct,gram,traceTerm,Fin.sum_univ_succ]
  ring

#print axioms trace_matrix
#print axioms trace_formula
end CDHDLog.HyperII.Lattice
