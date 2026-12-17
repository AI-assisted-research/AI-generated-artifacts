import QuinticDiscriminant
import FourElements
import PointTransfer

/-! A finite-field sufficient condition for the four-element reduction.
The two counts are numbers of solutions of polynomial equations. These
tests involve no abelian varieties or oracles. Provisional, lean_coder. -/
noncomputable section
namespace CDHDLog.Spectrum
open PointCount Filter Finset HyperII
open scoped Classical
variable {p : ℕ} [Fact p.Prime] (D : ZMod p) [hd : Fact (¬ IsSquare D)]

/-- Compute the candidate order from two affine solution counts. -/
def value (a : Fin 4 → ZMod p) : ℕ :=
  let f := quintic a
  ((Nat.card (Points f)+1)^2 + (Nat.card (Points (extend D f))+1) - 2*p) / 2

/-- Only p⁴ tuples are involved. -/
def orders : Finset ℕ :=
  (univ.filter fun a : Fin 4 → ZMod p => (quintic a).discr ≠ 0).image (value D)

theorem value_eq (hp : 2 < p) (a : Fin 4 → ZMod p) (hs : Squarefree (quintic a)) :
    value D a = Nat.card (Reduced (quintic a)) := by
  unfold value
  dsimp only
  rw [← point_identity D _ hp hs]
  omega

theorem mem_iff (hp : 2 < p) (m : ℕ) :
    m ∈ orders D ↔ ∃ (a : Fin 4 → ZMod p) (J : Jacobian (quintic a)),
      Squarefree (quintic a) ∧ cardJ J = m := by
  constructor
  · intro hm
    obtain ⟨a,ha,he⟩ := mem_image.mp hm
    have hg := Character.quintic_degree a
    have hs := (Picard.nonzero_discr hg).mp (mem_filter.mp ha).2
    let J := Divisor.jacobian hp hg hs
    let := J.finite
    exact ⟨a,J,hs,Nat.card_eq_fintype_card.symm.trans ((value_eq D hp a hs).symm.trans he)⟩
  · rintro ⟨a,J,hs,he⟩
    let := J.finite
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,
      (Picard.nonzero_discr (Character.quintic_degree a)).mpr hs⟩,
      (value_eq D hp a hs).trans (Nat.card_eq_fintype_card.trans he)⟩

theorem independent (hp : 2 < p) (D' : ZMod p) [Fact (¬ IsSquare D')] :
    orders D = orders D' := by
  ext m
  rw [mem_iff D hp,mem_iff D' hp]

/-- Re-express a good curve solely by the numerical eligibility test
of Proposition 2 on one of the two-count values. -/
theorem hit_iff (hp : 2 < p) (b : ℝ) :
    (∃ m ∈ orders D, eligible b ((p:ℝ)^2) m) ↔
      ∃ (a : Fin 4 → ZMod p) (J : Jacobian (quintic a)), goodCurve b _ J := by
  have h (m : ℕ) : eligible b ((p:ℝ)^2) m ↔
      (m:ℝ) ∈ interval ((p:ℝ)^2) ∧ Odd m ∧ Squarefree m ∧
        ∀ q : ℕ, q.Prime → q ∣ m →
          16 * b * Real.log p ^ 4 ≤ (q : ℝ) ∧ (q : ℝ) ≤ Real.log p ^ 4 := by
    unfold eligible
    rw [Real.log_pow]
    norm_num
    ring_nf
    simp
  constructor
  · rintro ⟨m,hm,he⟩
    obtain ⟨a,J,hs,rfl⟩ := (mem_iff D hp m).mp hm
    obtain ⟨hi,ho,hq,hl⟩ := (h _).mp he
    exact ⟨a,J,hs,rootless J ho,cyclic_of_squarefree J hq,ho,hq,hi,hl⟩
  · rintro ⟨a,J,hs,_,_,ho,hq,hi,hl⟩
    exact ⟨cardJ J,(mem_iff D hp _).mpr ⟨a,J,hs,rfl⟩,(h _).mpr ⟨hi,ho,hq,hl⟩⟩

#print axioms hit_iff
end CDHDLog.Spectrum
