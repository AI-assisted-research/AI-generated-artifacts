import WeilQuartic

/-! HyperII 8.2, specialized to the unit ideal. In the basis 1,t,π,tπ
where t=π+π̄, F and V are multiplication by π and π̄. The matrix L pairs
s,t' by the coefficient of tπ in s times the conjugate of t'. -/
noncomputable section
namespace CDHDLog.HyperII.Lattice
open Matrix Polynomial
abbrev M := Matrix (Fin 4) (Fin 4) ℤ

def F (p : ℕ) (a b : ℤ) : M :=
  !![0,0,-(p:ℤ),0; 0,0,0,-(p:ℤ); 1,0,0,-b; 0,1,1,a]
def V (p : ℕ) (a b : ℤ) : M :=
  !![0,-b,p,0; 1,a,0,p; -1,0,0,0; 0,-1,0,0]
def L (a : ℤ) : M :=
  !![0,0,0,-1; 0,0,-1,-a; 0,1,0,0; 1,a,0,0]
def positiveElement (f v : M) (a : ℤ) : M :=
  (f-v)*(2 • (f+v)-a • (1:M))

variable (p : ℕ) (a b : ℤ)

theorem product : F p a b * V p a b = p • (1:M) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [F,V,mul_apply,Fin.sum_univ_succ,one_apply]

theorem alternating : (L a)ᵀ = -L a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [L]

theorem duality : L a * F p a b = (V p a b)ᵀ * L a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [F,V,L,mul_apply,Fin.sum_univ_succ]
  ring

theorem unimodular : (L a).det = 1 := by
  rw [det_succ_row_zero]
  simp [L,Fin.sum_univ_succ,det_fin_three,submatrix,Fin.succAbove]

theorem charpoly : (F p a b).charpoly = quartic p a b := by
  rw [Matrix.charpoly,det_succ_row_zero]
  simp [F,Fin.sum_univ_succ,det_fin_three,submatrix,Fin.succAbove,
    charmatrix_apply,quartic]
  ring

#print axioms charpoly
end CDHDLog.HyperII.Lattice
