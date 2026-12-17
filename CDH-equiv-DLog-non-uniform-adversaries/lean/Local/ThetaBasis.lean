import ThetaOrbit
import ThetaSamples

/-! The p² translates form a basis, with the translations by V-kernel
permuting that basis exactly. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

open Finset
variable {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    {f : Plane → ℂ}

theorem Level.eigen_comb (hf : Level c 1 f) (s : Finset (Grid p))
    (d : Grid p → ℂ) (l : Z) (x : Plane) :
    move c p (stepF c l) (fun y => ∑ i ∈ s, d i * orbit c f i y) x =
    ∑ i ∈ s, d i * eigen c i l * orbit c f i x := by
  rw [move,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm, mul_assoc (d i),← hf.eigen_orbit]; rfl

theorem Level.orbit_indep (hf : Level c 1 f) (hn : f ≠ 0) (hp : Odd p) (hu : (b:ZMod p) ≠ 0)
    (d : Grid p → ℂ) (hd : ∀ x, combination (orbit c f) d x = 0) (i : Grid p) : d i = 0 := by
  suffices H : ∀ s : Finset (Grid p), i ∉ s → ∀ D : Grid p → ℂ,
      (∀ x, ∑ k ∈ insert i s, D k * orbit c f k x = 0) → D i = 0 from
    H (univ.erase i) (notMem_erase i _) d (by simpa [combination] using hd)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ D h
    obtain ⟨x,hx⟩ := Function.ne_iff.mp (orbit_ne c hn i)
    simpa [show orbit c f i x ≠ 0 from hx] using h x
  | @insert j s hj ih =>
    intro hi D h
    have hij := (not_or.mp (mt mem_insert.mpr hi)).1
    have his := (not_or.mp (mt mem_insert.mpr hi)).2
    obtain ⟨l,hl⟩ := Function.ne_iff.mp ((eigen_inj c hp hu).ne hij)
    let E (k : Grid p) := D k * (eigen c k l - eigen c j l)
    have h' (x : Plane) :
        ∑ k ∈ insert i (insert j s), E k * orbit c f k x = 0 := by
      have hh := hf.eigen_comb (insert i (insert j s)) D l x
      simp only [move,h,mul_zero] at hh
      simp only [E,mul_sub,sub_mul,sum_sub_distrib,← hh]
      simp_rw [mul_right_comm _ (eigen c j l),← sum_mul,h,zero_mul,sub_self]
    have he := ih his E (fun x => by
      have h₀ := h' x
      rw [insert_comm,Finset.sum_insert (by simp [Ne.symm hij,hj])] at h₀
      simpa only [show E j = 0 by simp [E],zero_mul,zero_add] using h₀)
    exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hl)

theorem Level.orbit_inj (hf : Level c 1 f) (hn : f ≠ 0) (hp : Odd p) (hu : (b:ZMod p) ≠ 0)
    {D E : Grid p → ℂ}
    (h : ∀ x, combination (orbit c f) D x = combination (orbit c f) E x) : D = E := by
  funext i; apply sub_eq_zero.mp
  apply hf.orbit_indep hn hp hu (D-E) _ i
  intro x; simpa [combination,sub_mul,sum_sub_distrib,sub_eq_zero] using h x

theorem Level.expand (hf : Level c 1 f) (hn : f ≠ 0) (hp : Odd p) (ha : Odd a)
    (hb : Odd b) (hu : (b:ZMod p) ≠ 0) {g : Plane → ℂ} (hg : Level c p g) :
    ∃ D, ∀ x, combination (orbit c f) D x = g x := by
  let V (i : Grid p) : sections c p := ⟨orbit c f i,hf.orbit_level hp ha hb i⟩
  have he (D : Grid p → ℂ) (x : Plane) :
      ((∑ i, D i • V i : sections c p).val) x = combination (orbit c f) D x := by
    simp [V,combination]
  have hi : LinearIndependent ℂ V := by
    apply Fintype.linearIndependent_iff.mpr
    intro D hD
    apply hf.orbit_indep hn hp hu
    intro x; rw [← he,hD]; rfl
  have ht := hi.span_eq_top_of_card_eq_finrank (le_antisymm hi.fintype_card_le_finrank
    (by rw [grid_card]; exact dim_sections c p))
  obtain ⟨D,hD⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    (show (⟨g,hg⟩ : sections c p) ∈ Submodule.span ℂ (Set.range V) from ht.symm ▸
      Submodule.mem_top)
  exact ⟨D,fun x => by rw [← he,hD]⟩

#print axioms Level.expand
end CDHDLog.HyperII.Series
