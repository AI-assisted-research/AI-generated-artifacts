import ThetaSamples

/-! A p-th power theta section has only the central coefficient after
reduction. Mixed products test the change under an order-p translation,
and parity identifies the surviving eigenspace. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Finset
variable {Γ X G : Type} [LinearOrderedCommGroupWithZero Γ] [AddCommGroup G] [Fintype G]
    {v : Valuation ℂ Γ} {T : Set X} {B : G → X → ℂ} {p : ℕ} [hp : Fact p.Prime]

def Mixed (p : ℕ) (v : Valuation ℂ Γ) (T : Set X) (B : G → X → ℂ)
    (f g : X → ℂ) (χ : G → ℂ) :=
  ∀ x ∈ T, ∀ y ∈ T, ∃ (z : X) (d : G → ℂ), z ∈ T ∧
    (∀ w ∈ T, v (combination B d w) ≤ 1) ∧
    combination B d z = f x * f y ^ (p-1) ∧
    combination B (fun i => d i * χ i) z = g x * g y ^ (p-1)

namespace Samples
variable (S : Samples p v T B)
include S

theorem separate {a χ : G → ℂ} {f g : X → ℂ} (hχ : ∀ i, χ i ^ p = 1)
    (hf : ∀ x ∈ T, v (f x) ≤ 1) (hg : ∀ x ∈ T, v (g x) ≤ 1)
    (he : ∀ x ∈ T, combination B a x = f x ^ p)
    (he' : ∀ x ∈ T, combination B (fun i => a i * χ i) x = g x ^ p)
    (hu : ∃ y ∈ T, v (f y) = 1) (hm : Mixed p v T B f g χ)
    {i j : G} (hi : v (a i) = 1) (hj : v (a j) = 1) : χ i = χ j := by
  by_contra hn
  have hj' := pow_unit v hp.out.ne_zero (hχ j)
  have hj0 := v.ne_zero_iff.mp (hj' ▸ one_ne_zero : v (χ j) ≠ 0)
  let ζ := χ i / χ j
  have hz : ζ^p = 1 := by rw [div_pow,hχ,hχ,div_one]
  have hn' : ζ ≠ 1 := mt (div_eq_one_iff_eq hj0).mp hn
  have hs := p_root_small S.small hz
  have hpos := v.pos_iff.mpr (sub_ne_zero.mpr hn')
  obtain ⟨y,hy,hy'⟩ := hu
  have hdiff (x : X) (hx : x ∈ T) :
      v (g x * g y ^ (p-1) - f x * f y ^ (p-1)) ≤ v (ζ-1) := by
    obtain ⟨z,d,hz',hd,h₁,h₂⟩ := hm x hx y hy
    rw [← h₁,← h₂]
    exact S.difference hd hz hn' hχ hz'
  have hy'' : v (g y * g y ^ (p-1)) = 1 := by
    have h : v (f y * f y ^ (p-1)) = 1 := by simp [hy']
    exact (v.map_eq_of_sub_lt ((hdiff y hy).trans_lt (hs.trans_eq h.symm))).trans h
  have hgy : v (g y ^ (p-1)) = 1 := by
    apply le_antisymm
    · rw [map_pow]; exact pow_le_one₀ zero_le (hg _ hy)
    exact hy''.symm.le.trans (by rw [map_mul]; exact mul_le_of_le_one_left zero_le (hg _ hy))
  let C := (g y ^ (p-1))^p
  let D := (f y ^ (p-1))^p
  let d := fun k => a k * (χ k * C - D)
  have hc : ∀ k, v (d k) < v (ζ-1) := by
    apply S.strict hpos
    intro x hx
    have e : combination B d x = (g x * g y ^ (p-1))^p - (f x * f y ^ (p-1))^p := by
      rw [mul_pow,mul_pow,← he x hx,← he' x hx]
      simp only [combination,sum_mul,← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by unfold d C D; ring
    rw [e]
    apply power_improves S.small hpos hs _ _ (hdiff x hx)
    · rw [map_mul,hgy,mul_one]; exact hg _ hx
    · simpa [hy'] using hf x hx
  have hi' := hc i
  have hj'' := hc j
  simp only [d,map_mul,hi,hj,one_mul] at hi' hj''
  have h := (v.map_sub _ _).trans_lt (max_lt hi' hj'')
  rw [show χ i * C - D - (χ j * C - D) = (ζ-1) * χ j * C by
      unfold ζ; field_simp; ring,
    map_mul,map_mul,hj',mul_one,show v C = 1 by rw [map_pow,hgy,one_pow],mul_one] at h
  exact lt_irrefl _ h

theorem central {a : G → ℂ} {f : X → ℂ}
    (hf : ∀ x ∈ T, v (f x) ≤ 1) (hu : ∃ y ∈ T, v (f y) = 1)
    (he : ∀ x ∈ T, combination B a x = f x ^ p)
    (hs : ∀ x ∈ T, combination B (fun i => a (-i)) x = f x ^ p)
    (h : ∀ i : G, i ≠ 0 → ∃ (χ : G → ℂ) (g : X → ℂ),
      (∀ j, χ j ^ p = 1) ∧ χ i ≠ χ (-i) ∧ (∀ x ∈ T, v (g x) ≤ 1) ∧
      (∀ x ∈ T, combination B (fun j => a j * χ j) x = g x ^ p) ∧
      Mixed p v T B f g χ) :
    v (a 0) = 1 ∧ ∀ i, i ≠ 0 → v (a i) < 1 := by
  have ha := S.le (a:=a) (r:=1) (fun x hx => by
    rw [he x hx,map_pow]; exact pow_le_one₀ zero_le (hf x hx))
  have hs' := S.inj (a:=a) (b:=fun i => a (-i)) (fun x hx => (he x hx).trans (hs x hx).symm)
  have hw (i : G) (hi : i ≠ 0) : v (a i) < 1 := by
    obtain ⟨χ,g,hχ,hn,hg,he',hm⟩ := h i hi
    apply lt_of_le_of_ne (ha i)
    intro e
    exact hn (S.separate hχ hf hg he he' hu hm e (by rw [← (show a i = a (-i) from congrFun hs' i),e]))
  refine ⟨(ha 0).eq_or_lt.resolve_right ?_,hw⟩
  intro hn
  obtain ⟨x,hx,hx'⟩ := hu
  have hsmall : v (combination B a x) < 1 := by
    apply v.map_sum_lt one_ne_zero
    intro i _
    rw [map_mul]
    apply (mul_le_of_le_one_right zero_le (S.bound x hx i)).trans_lt
    by_cases h : i = 0
    · rwa [h]
    exact hw _ h
  rw [he x hx,map_pow,hx',one_pow] at hsmall
  exact lt_irrefl _ hsmall

#print axioms central
end Samples
end CDHDLog.HyperII.Series
