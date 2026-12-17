import ThetaLinearForms

/-! Affine points and the five lines joining a finite branch point to infinity. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

def br (c : CMRoots p a b) (i : Five) := pt c (some i)
def L (i : Five) := D.lin none (some i)
def E (i j : Five) := D.lin (some i) (some j)
def Affine (x : Plane) := D.Cut x ∧ x ∉ D.null

theorem E_swap (i j : Five) (x : Plane) : D.E i j x = D.E j i x := D.lin_swap _ _ _
theorem affine_pt (i : Five) : D.Affine (br c i) :=
  ⟨D.pt_cut _,mt (D.pt_zero _).mp (Option.some_ne_none i)⟩
theorem affine_base : D.Affine D.basePt :=
  ⟨D.generic_base.1,by simpa only [D.mem_null,pt_origin] using D.generic_base.2 none⟩
@[simp] theorem L_base (i : Five) : D.L i D.basePt = 1 := D.lin_base (by simp)

variable {i j k : Five} {x : Plane}

theorem E_base (hij : i ≠ j) : D.E i j D.basePt = 1 := D.lin_base (mt Option.some.inj hij)
@[simp] theorem L_origin (i : Five) : D.L i 0 = 0 := by
  apply (D.lin_zero (by simp : (none : Label) ≠ some i) D.cut_zero).mpr
  exact Or.inl (by rw [pt_origin])
theorem E_origin (hij : i ≠ j) : D.E i j 0 ≠ 0 := by
  simpa only [E,pt_origin] using
    (D.lin_pt (mt Option.some.inj hij) none).mpr ⟨by simp,by simp⟩

theorem L_zero (hx : D.Affine x) (i : Five) :
    D.L i x = 0 ↔ D.Same x (br c i) := by
  rw [L,D.lin_zero (by simp) hx.1,pt_origin,← D.mem_null,or_iff_right hx.2,br]

theorem E_zero (hx : D.Cut x) (hij : i ≠ j) :
    D.E i j x = 0 ↔ D.Same x (br c i) ∨ D.Same x (br c j) :=
  D.lin_zero (mt Option.some.inj hij) hx
@[simp] theorem same_br (i j : Five) : D.Same (br c i) (br c j) ↔ i = j := by
  rw [br,br,D.pt_same,Option.some.injEq]
@[simp] theorem L_br (i j : Five) : D.L i (br c j) = 0 ↔ j = i := by
  rw [D.L_zero (D.affine_pt _),D.same_br]
theorem L_br_ne (hij : i ≠ j) : D.L i (br c j) ≠ 0 := mt (D.L_br _ _).mp hij.symm
theorem E_br (hij : i ≠ j) : D.E i j (br c i) = 0 :=
  (D.E_zero (D.affine_pt _).1 hij).mpr (.inl (D.same_refl _))
theorem E_br' (hij : i ≠ j) : D.E i j (br c j) = 0 :=
  (D.E_zero (D.affine_pt _).1 hij).mpr (.inr (D.same_refl _))

theorem choose_line (hx : D.Affine x) (i j : Five) :
    ∃ k : Five, k ≠ i ∧ k ≠ j ∧ D.L k x ≠ 0 := by
  have H : ∀ i j k : Five, ∃ l, l ≠ i ∧ l ≠ j ∧ l ≠ k := by decide
  by_cases h : ∃ t, D.L t x = 0
  · obtain ⟨t,ht⟩ := h
    obtain ⟨l,hl,hl',hn⟩ := H i j t
    exact ⟨l,hl,hl',fun hh => hn ((D.same_br _ _).mp
      (((D.L_zero hx _).mp hh).symm.trans ((D.L_zero hx _).mp ht)))⟩
  · obtain ⟨l,hl,hl',_⟩ := H i j i
    exact ⟨l,hl,hl',fun he => h ⟨l,he⟩⟩

#print axioms choose_line

end Normalized
end CDHDLog.HyperII.Series
