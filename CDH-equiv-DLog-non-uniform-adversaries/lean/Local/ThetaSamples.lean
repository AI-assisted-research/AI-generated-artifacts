import ThetaCirculant

/-! Testing coefficients on one orbit of translations. The sampled
matrix differs from a circulant by a unit factor in each row. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Finset
variable {Γ X G : Type} [LinearOrderedCommGroupWithZero Γ] [AddCommGroup G] [Fintype G]

def combination (B : G → X → ℂ) (a : G → ℂ) (x : X) := ∑ i, a i * B i x

structure Samples (p : ℕ) (v : Valuation ℂ Γ) (T : Set X) (B : G → X → ℂ) : Prop where
  small : v p < 1
  exponent : ∀ i : G, p • i = 0
  bound : ∀ x ∈ T, ∀ i, v (B i x) ≤ 1
  orbit : ∃ t ∈ T, v (∑ i, B i t) = 1 ∧ ∀ j, ∃ y ∈ T, ∃ w,
    v w = 1 ∧ ∀ i, B (i+j) t = w * B i y

namespace Samples
variable {v : Valuation ℂ Γ} {T : Set X} {B : G → X → ℂ} {p : ℕ} [hp : Fact p.Prime]
    (S : Samples p v T B)

include S

theorem strict {r : Γ} (hr : 0 < r) {a : G → ℂ} (ha : ∀ x ∈ T, v (combination B a x) < r) :
    ∀ i, v (a i) < r := by
  obtain ⟨t,ht,hu,H⟩ := S.orbit
  apply coefficients_lt S.small S.exponent a (fun i => B i t) (S.bound t ht) hu hr
  intro j
  obtain ⟨y,hy,w,hw,e⟩ := H j
  rw [show ∑ i, a i * B (i+j) t = w * combination B a y by
    rw [combination,mul_sum]
    exact sum_congr rfl fun i _ => by rw [e,mul_left_comm]]
  rw [map_mul,hw,one_mul]
  exact ha y hy

theorem le {r : Γ} {a : G → ℂ} (ha : ∀ x ∈ T, v (combination B a x) ≤ r) :
    ∀ i, v (a i) ≤ r := by
  intro i
  by_contra! h
  have hh := S.strict (zero_le.trans_lt h) (a := a) (fun x hx => (ha x hx).trans_lt h) i
  exact lt_irrefl _ hh

theorem inj {a b : G → ℂ} (he : ∀ x ∈ T, combination B a x = combination B b x) : a = b := by
  have h : ∀ x ∈ T, v (combination B (a-b) x) ≤ 0 := by
    intro x hx
    rw [show combination B (a-b) x = combination B a x - combination B b x by
      simp [combination,sub_mul,sum_sub_distrib],he x hx,sub_self,map_zero]
  ext i
  exact sub_eq_zero.mp (v.zero_iff.mp (nonpos_iff_eq_zero.mp (S.le h i)))

/-- Every bounded section changes by at most the distance of a
nontrivial p-th root of unity from one. -/
theorem difference {a : G → ℂ} (ha : ∀ x ∈ T, v (combination B a x) ≤ 1)
    {ζ : ℂ} (hz : ζ^p = 1) (hne : ζ ≠ 1) {χ : G → ℂ} (hχ : ∀ i, χ i ^ p = 1)
    {x : X} (hx : x ∈ T) :
    v (combination B (fun i => a i * χ i) x - combination B a x) ≤ v (ζ-1) := by
  rw [combination,combination,← sum_sub_distrib]
  apply v.map_sum_le
  intro i _
  rw [show a i * χ i * B i x - a i * B i x = a i * B i x * (χ i - 1) by ring,
    map_mul,map_mul]
  apply le_trans _ (root_dist (v := v) hz hne (hχ i))
  exact mul_le_of_le_one_left zero_le
    ((mul_le_of_le_one_left zero_le (S.le ha _)).trans (S.bound _ hx _))

#print axioms difference
end Samples
end CDHDLog.HyperII.Series
