import IdealClass

/-! Any nonzero integral ideal in the affine coordinate ring has a
polynomial basis bu, b(Y−v) with u monic and u dividing f−v².
The two generators come from the intersection with the polynomial
subring and the projection onto the coefficient of Y. -/
noncomputable section
namespace CDHDLog.Divisor
open Polynomial
variable {p : ℕ} [Fact p.Prime] {f : Pol p}

def imaginary (I : Ideal (Coord f)) : Ideal (Pol p) where
  carrier := {a | ∃ z ∈ I, z.im = a}
  add_mem' := by
    rintro a b ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x+y,I.add_mem hx hy,rfl⟩
  zero_mem' := ⟨0,I.zero_mem,rfl⟩
  smul_mem' := by
    rintro a b ⟨x,hx,rfl⟩
    exact ⟨embed f a*x,I.mul_mem_left _ hx,by simp⟩

theorem poly_gen (I : Ideal (Pol p)) (hn : ∃ t ∈ I, t ≠ 0) :
    ∃ b : Pol p, b.Monic ∧ ∀ x, x ∈ I ↔ b ∣ x := by
  let c := Submodule.IsPrincipal.generator I
  have hh (x : Pol p) : x ∈ I ↔ c ∣ x := by
    rw [← Ideal.mem_span_singleton,show Ideal.span {c} = I from Ideal.span_singleton_generator I]
  obtain ⟨t,ht,ht'⟩ := hn
  have hc : c ≠ 0 := by
    have := (hh t).mp ht
    rintro h
    exact ht' (by simpa [h] using this)
  exact ⟨normalize c,monic_normalize hc,fun x =>
    (hh x).trans (normalize_associated c).dvd_iff_dvd_left.symm⟩

theorem intersection_nonzero (hf : f.natDegree = 5) {I : Ideal (Coord f)} (hi : I ≠ ⊥) :
    ∃ t : Pol p, embed f t ∈ I ∧ t ≠ 0 := by
  have hn : ∃ z ∈ I, z ≠ 0 := by
    by_contra! h
    exact hi (eq_bot_iff.mpr fun z hz => h z hz)
  obtain ⟨z,hz,hz'⟩ := hn
  refine ⟨QuadraticAlgebra.norm z,?_,norm_ne hf hz'⟩
  rw [embed,QuadraticAlgebra.algebraMap_norm_eq_mul_star,mul_comm]
  exact I.mul_mem_left _ hz

theorem imaginary_real {I : Ideal (Coord f)} {z : Coord f} (hz : z ∈ I) : z.re ∈ imaginary I :=
  ⟨Yminus f 0*z,I.mul_mem_left _ hz,by simp [Yminus]⟩

theorem basis_data (hf : f.natDegree = 5) {I : Ideal (Coord f)} (hi : I ≠ ⊥) :
    ∃ b u v : Pol p, b ≠ 0 ∧ u.Monic ∧
      (∀ x, embed f x ∈ I ↔ b*u ∣ x) ∧ (∀ z ∈ I, b ∣ z.im) ∧
      embed f b * Yminus f v ∈ I := by
  obtain ⟨t,ht,ht'⟩ := intersection_nonzero hf hi
  obtain ⟨g,hg,hg'⟩ := poly_gen (Ideal.comap (embed f) I) ⟨t,ht,ht'⟩
  obtain ⟨b,hb,hb'⟩ := poly_gen (imaginary I) ⟨t,imaginary_real ht,ht'⟩
  have hgi : embed f g ∈ I := (hg' g).mpr (dvd_refl _)
  obtain ⟨u,hu⟩ := (hb' g).mp (imaginary_real hgi)
  have hm := hb.of_mul_monic_left (show (b*u).Monic by rw [← hu]; exact hg)
  obtain ⟨z,hz,hz'⟩ := (hb' b).mpr (dvd_refl _)
  obtain ⟨v,hv⟩ := (hb' z.re).mp (imaginary_real hz)
  refine ⟨b,u,-v,hb.ne_zero,hm,fun x => by rw [← hu]; exact hg' x,
    fun w hw => (hb' w.im).mp ⟨w,hw,rfl⟩,?_⟩
  rwa [show embed f b * Yminus f (-v) = z by
    apply QuadraticAlgebra.ext <;> simp [Yminus,hv,hz']]

#print axioms basis_data

theorem basis (hf : f.natDegree = 5) {I : Ideal (Coord f)} (hi : I ≠ ⊥) :
    ∃ b u v : Pol p, b ≠ 0 ∧ u.Monic ∧ u ∣ f-v^2 ∧
      I = line (embed f b) * pairId f u v := by
  obtain ⟨b,u,v,hb,hu,hr,hi,hv⟩ := basis_data hf hi
  refine ⟨b,u,v,hb,hu,?_,?_⟩
  · have hh := I.mul_mem_left (Yminus f (-v)) hv
    rw [mul_comm,mul_assoc,opposite,← map_mul,hr] at hh
    exact (mul_dvd_mul_iff_left hb).mp hh
  apply le_antisymm
  · intro z hz
    obtain ⟨k,hk⟩ := hi z hz
    have hc : z - embed f k * (embed f b * Yminus f v) = embed f (z.re+b*k*v) := by
      apply QuadraticAlgebra.ext <;> simp [Yminus,hk] <;> ring
    have ht := I.sub_mem hz (I.mul_mem_left (embed f k) hv)
    rw [hc,hr] at ht
    obtain ⟨w,hw⟩ := ht
    apply Ideal.mem_span_singleton_mul.mpr
    refine ⟨embed f w*embed f u+embed f k*Yminus f v,
      Ideal.mem_span_pair.mpr ⟨_,_,rfl⟩,?_⟩
    rw [sub_eq_iff_eq_add.mp hc,hw,map_mul,map_mul]
    ring
  · apply Ideal.span_singleton_mul_le_iff.mpr
    intro z hz
    obtain ⟨r,s,rfl⟩ := Ideal.mem_span_pair.mp hz
    have hh := (hr (b*u)).mpr (dvd_refl _)
    rw [map_mul] at hh
    rw [mul_add,mul_left_comm _ r,mul_left_comm _ s]
    exact I.add_mem (I.mul_mem_left r hh) (I.mul_mem_left s hv)

#print axioms basis
end CDHDLog.Divisor
