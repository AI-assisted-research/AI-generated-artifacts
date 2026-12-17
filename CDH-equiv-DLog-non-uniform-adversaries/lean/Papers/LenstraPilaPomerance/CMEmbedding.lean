import CMOrientation

/-! The two nonzero rows evaluating the lattice basis intertwine the
integer F and V matrices with the chosen pairs of complex roots. They
therefore evaluate the matrix ι at the two positive imaginary values. -/
noncomputable section
namespace CDHDLog.HyperII.Lattice
open Matrix
open scoped ComplexConjugate

def row (x y : ℂ) : Fin 4 → ℂ := ![1,x+y,x,(x+y)*x]

def embedding (f v : M) (x y : ℂ) : Prop :=
  ∃ e : Fin 4 → ℂ, e ≠ 0 ∧ e ᵥ* f.map (Int.cast : ℤ → ℂ) = x • e ∧
    e ᵥ* v.map (Int.cast : ℤ → ℂ) = y • e

variable {p : ℕ} {a b : ℤ}

theorem evaluation {x y u v : ℂ} (h : Quartet p a b x y u v) :
    embedding (F p a b) (V p a b) x y := by
  refine ⟨row x y,fun h => one_ne_zero (show (1:ℂ)=0 from congrFun h 0),?_,?_⟩
  · funext i
    fin_cases i <;> simp [F,vecMul,dotProduct,row,Fin.sum_univ_succ]
    all_goals try rw [← h.xy]
    all_goals try rw [← h.sum,← h.prod]
    all_goals ring
  · funext i
    fin_cases i <;> simp [V,vecMul,dotProduct,row,Fin.sum_univ_succ]
    all_goals try rw [← h.xy]
    all_goals try rw [← h.sum,← h.prod]
    all_goals ring

variable [Fact p.Prime]

theorem selected (c : CMRoots p a b) :
    embedding (F p a b) (V p a b) c.x c.y ∧ embedding (F p a b) (V p a b) c.u c.v := by
  rw [c.first,c.second]
  have h := c.complex
  exact ⟨evaluation h,evaluation (p:=p) (a:=a) (b:=b) (u:=c.x) (v:=conj (c.x:ℂ))
    ⟨h.uv,h.xy,by rw [add_comm,h.sum],by rw [mul_comm,h.prod]⟩⟩

#print axioms selected
end CDHDLog.HyperII.Lattice
