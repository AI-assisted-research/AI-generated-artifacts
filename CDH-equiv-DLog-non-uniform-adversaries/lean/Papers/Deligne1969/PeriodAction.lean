import ComplexTorus

/-! The Frobenius and its adjoint on the analytic universal cover.
Their actions on the period lattice are the original integral matrices. -/
noncomputable section
namespace CDHDLog.HyperII.Period
open Matrix hiding row
open CDHDLog.HyperII.Lattice
open scoped ComplexConjugate

variable {p : ℕ} [Fact p.Prime] {a b : ℤ}

theorem to_row (x : ℂ) (z : Integers) :
    component x (fun i => (z i : ℝ)) = row x (conj x) ⬝ᵥ (fun i => (z i : ℂ)) := by
  have he : x+conj x = ((2*x.re:ℝ):ℂ) := by apply Complex.ext <;> simp; ring
  simp [component,row,dotProduct,he,Fin.sum_univ_succ]
  ring

omit [Fact p.Prime] in
theorem row_action {x y u v : ℂ} (h : Quartet p a b x y u v) (z : Integers) :
    row x y ⬝ᵥ (fun i => ((F p a b *ᵥ z) i : ℂ)) = x * (row x y ⬝ᵥ (fun i => (z i : ℂ))) ∧
    row x y ⬝ᵥ (fun i => ((V p a b *ᵥ z) i : ℂ)) = y * (row x y ⬝ᵥ (fun i => (z i : ℂ))) := by
  simp [row,dotProduct,Matrix.mulVec,Fin.sum_univ_succ,F,V]
  rw [← h.xy,← h.sum,← h.prod]
  constructor <;> ring

variable (c : CMRoots p a b)

def frob : Plane →ₗ[ℂ] Plane where
  toFun z := (c.x*z.1,c.u*z.2)
  map_add' _ _ := by simp [mul_add]
  map_smul' _ _ := by simp; constructor <;> ring

def versch : Plane →ₗ[ℂ] Plane where
  toFun z := (conj (c.x:ℂ)*z.1,conj (c.u:ℂ)*z.2)
  map_add' _ _ := by simp [mul_add]
  map_smul' _ _ := by simp; constructor <;> ring

theorem on_periods (z : Integers) :
    frob c (point c z) = point c (F p a b *ᵥ z) ∧
    versch c (point c z) = point c (V p a b *ᵥ z) := by
  have h := c.complex
  have h' : Quartet p a b (c.u:ℂ) (conj (c.u:ℂ)) (c.x:ℂ) (conj (c.x:ℂ)) :=
    ⟨h.uv,h.xy,by rw [add_comm,h.sum],by rw [mul_comm,h.prod]⟩
  obtain ⟨h₁,h₂⟩ := row_action h z
  obtain ⟨h₃,h₄⟩ := row_action h' z
  have hh (t : Integers) : point c t =
      (row c.x (conj (c.x:ℂ)) ⬝ᵥ (fun i => (t i : ℂ)),
        row c.u (conj (c.u:ℂ)) ⬝ᵥ (fun i => (t i : ℂ))) :=
    Prod.ext (to_row _ _) (to_row _ _)
  simp only [hh,h₁,h₂,h₃,h₄]
  exact ⟨rfl,rfl⟩

theorem adjoint (z w : Plane) :
    hermitian c (frob c z) w = hermitian c z (versch c w) := by
  simp [hermitian,frob,versch]
  ring

theorem similitude (z w : Plane) :
    hermitian c (frob c z) (frob c w) = p * hermitian c z w := by
  have h := c.complex
  have he : versch c (frob c w) = (p:ℂ) • w := by
    apply Prod.ext
    · change conj (c.x:ℂ) * (c.x*w.1) = (p:ℂ)*w.1
      rw [← mul_assoc,mul_comm (conj _),h.xy]
    · change conj (c.u:ℂ) * (c.u*w.2) = (p:ℂ)*w.2
      rw [← mul_assoc,mul_comm (conj _),h.uv]
  rw [adjoint,he,← hermitian_star,hermitian_linear,map_mul,map_natCast,hermitian_star]

#print axioms on_periods
#print axioms similitude
end CDHDLog.HyperII.Period
