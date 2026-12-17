import PairIdeal

/-! Squarefreeness implies invertibility of each pair ideal, using a
Bézout identity for u, v and (f−v²)/u. -/
noncomputable section
namespace CDHDLog.Divisor
open Polynomial
variable {p : ℕ} [Fact p.Prime] {f u v w s : Pol p}

theorem prod_le {D : Ideal (Coord f)}
    (h₁ : embed f u * embed f w ∈ D)
    (h₂ : embed f u * Yminus f s ∈ D)
    (h₃ : Yminus f v * embed f w ∈ D)
    (h₄ : Yminus f v * Yminus f s ∈ D) :
    pairId f u v * pairId f w s ≤ D := by
  rw [pairId,pairId,Ideal.span_pair_mul_span_pair,Ideal.span_le]
  intro z hz
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄

theorem bezout (hs : Squarefree f) (hw : f-v^2 = u*w) :
    ∃ a b c, a*u + b*v + c*w = 1 := by
  let g := EuclideanDomain.gcd u v
  let d := EuclideanDomain.gcd g w
  have hd : d ∣ g := EuclideanDomain.gcd_dvd_left _ _
  have hu : d ∣ u := hd.trans (EuclideanDomain.gcd_dvd_left _ _)
  have hv : d ∣ v := hd.trans (EuclideanDomain.gcd_dvd_right _ _)
  have ht : d ∣ w := EuclideanDomain.gcd_dvd_right _ _
  have hunit : IsUnit d := by
    apply hs
    rw [show f = u*w+v^2 by rw [← hw,sub_add_cancel],sq]
    exact dvd_add (mul_dvd_mul hu ht) (mul_dvd_mul hv hv)
  obtain ⟨z,hz⟩ := hunit.exists_right_inv
  refine ⟨EuclideanDomain.gcdA u v*EuclideanDomain.gcdA g w*z,
    EuclideanDomain.gcdB u v*EuclideanDomain.gcdA g w*z,EuclideanDomain.gcdB g w*z,?_⟩
  have hg : g = _ := EuclideanDomain.gcd_eq_gcd_ab u v
  have he : d = _ := EuclideanDomain.gcd_eq_gcd_ab g w
  rw [← hz,he]
  linear_combination -(EuclideanDomain.gcdA g w*z)*hg

theorem opposite (f v : Pol p) : Yminus f v * Yminus f (-v) = embed f (f-v^2) := by
  apply QuadraticAlgebra.ext
  · rw [embed_re]; simp [Yminus]; ring
  · rw [embed_im]; simp [Yminus]

theorem norm_id (hp : 2 < p) (hs : Squarefree f) (hd : u ∣ f-v^2) :
    pairId f u v * pairId f u (-v) = line (embed f u) := by
  apply le_antisymm
  · apply prod_le
    · exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
    · exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
    · exact Ideal.mem_span_singleton.mpr (dvd_mul_left _ _)
    · rw [opposite,Ideal.mem_span_singleton,embed_dvd]
      exact hd
  let I := pairId f u v * pairId f u (-v)
  apply (Ideal.span_singleton_le_iff_mem I).mpr
  obtain ⟨w,hw⟩ := hd
  obtain ⟨a,b,c,hb⟩ := bezout hs hw
  have h₁ : embed f (u*u) ∈ I := by
    rw [map_mul]
    exact Ideal.mul_mem_mul (first _ _ _) (first _ _ _)
  have h₂ : embed f (v*u) ∈ I := by
    have hh := Ideal.mul_mem_mul (first f u v) (second f u (-v))
    have hj := Ideal.mul_mem_mul (second f u v) (first f u (-v))
    have ht := I.sub_mem hh hj
    have hn : (2 : ZMod p) ≠ 0 := by
      intro h
      have := congrArg ZMod.val h
      rw [ZMod.val_ofNat_of_lt hp,ZMod.val_zero] at this
      norm_num at this
    have he : Yminus f (-v) - Yminus f v = embed f (C 2 * v) := by
      apply QuadraticAlgebra.ext
      · rw [embed_re,map_ofNat]; simp [Yminus]; ring
      · rw [embed_im]; simp [Yminus]
    rw [mul_comm (Yminus f v),← mul_sub,he,← map_mul] at ht
    have hn' : C (2 : ZMod p)⁻¹ * C 2 = 1 := by rw [← C_mul,inv_mul_cancel₀ hn,C_1]
    have hu := I.mul_mem_left (embed f (C (2 : ZMod p)⁻¹)) ht
    rw [← map_mul,mul_comm u,← mul_assoc,← mul_assoc,hn',one_mul] at hu
    exact hu
  have h₃ := Ideal.mul_mem_mul (second f u v) (second f u (-v))
  rw [opposite,hw,mul_comm u] at h₃
  have he := I.add_mem (I.add_mem (I.mul_mem_left (embed f a) h₁) (I.mul_mem_left (embed f b) h₂))
    (I.mul_mem_left (embed f c) h₃)
  rw [← map_mul,← map_mul,← map_mul,← map_add,← map_add,← mul_assoc,← mul_assoc,
    ← mul_assoc,← add_mul,← add_mul,hb,one_mul] at he
  exact he

#print axioms norm_id
end CDHDLog.Divisor
