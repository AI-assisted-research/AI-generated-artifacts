import IdealNorm

/-! Composition in the coordinate ring. Each generator of the product is
a multiple of the common divisor d, with quotient in the composed ideal. -/
noncomputable section
namespace CDHDLog.Divisor
open Polynomial Machine.CantorCode
variable {p : ℕ} [Fact p.Prime] {f : Pol p} {a b : Reduced f} {z : Data p}

theorem generator_mem (hz : z.valid a b) (t : Coord f)
    (hr : z.d ∣ t.re) (hi : z.d ∣ t.im)
    (he : a.u*b.u ∣ z.d*t.re+t.im*numerator z f a.u a.v b.u b.v) :
    t ∈ line (embed f z.d) * pairId f (U z a.u b.u) (V z f a.u a.v b.u b.v) := by
  obtain ⟨r,hr⟩ := hr
  obtain ⟨i,hi⟩ := hi
  let w : Coord f := ⟨r,i⟩
  have hw : t = embed f z.d*w := by
    apply QuadraticAlgebra.ext <;> simp [w,hr,hi]
  rw [hw]
  apply Ideal.mul_mem_mul (Ideal.mem_span_singleton.mpr (dvd_refl _))
  apply contains
  let g := U z a.u b.u
  let n := numerator z f a.u a.v b.u b.v
  have hd : z.d^2 ∣ a.u*b.u := by rw [sq]; exact mul_dvd_mul hz.2.1 hz.2.2.1
  have hu : z.d^2*g = a.u*b.u := EuclideanDomain.mul_div_cancel' (pow_ne_zero _ hz.1.ne_zero) hd
  have hn : z.d*(n/z.d) = n := EuclideanDomain.mul_div_cancel' hz.1.ne_zero (numerator_dvd hz)
  have hh : g ∣ r+i*(n/z.d) := by
    apply (mul_dvd_mul_iff_left (pow_ne_zero 2 hz.1.ne_zero)).mp
    rw [hu,show z.d^2*(r+i*(n/z.d)) = z.d*t.re+t.im*n by
      rw [hr,hi]; linear_combination z.d*i*hn]
    exact he
  change g ∣ r+i*((n/z.d)%g)
  rw [EuclideanDomain.mod_eq_sub_mul_div]
  obtain ⟨k,hk⟩ := hh
  exact ⟨k-i*((n/z.d)/g),by linear_combination hk⟩

theorem composition_le (hz : z.valid a b) :
    rep a * rep b ≤ line (embed f z.d) * pairId f (U z a.u b.u) (V z f a.u a.v b.u b.v) := by
  have hu := hz.2.1
  have hw := hz.2.2.1
  have hv := hz.2.2.2.1
  have he := hz.2.2.2.2
  obtain ⟨h,hh⟩ := a.divisor
  obtain ⟨k,hk⟩ := b.divisor
  apply prod_le
  · apply generator_mem hz <;> simp only [← map_mul,embed_re,embed_im,zero_mul,add_zero]
    · exact dvd_mul_of_dvd_left hu _
    · exact dvd_zero _
    · exact dvd_mul_left _ _
  · apply generator_mem hz <;> simp [Yminus]
    · exact dvd_mul_of_dvd_left hu _
    · exact hu
    · refine ⟨z.s*(a.v-b.v)+z.t*k,?_⟩
      rw [he,numerator]
      linear_combination a.u*z.t*hk
  · apply generator_mem hz <;> simp [Yminus]
    · exact dvd_mul_of_dvd_right hw _
    · exact hw
    · refine ⟨z.r*(b.v-a.v)+z.t*h,?_⟩
      rw [he,numerator]
      linear_combination b.u*z.t*hh
  · apply generator_mem hz <;> simp [Yminus]
    · convert dvd_add (dvd_mul_of_dvd_right hv a.v) (hu.trans a.divisor) using 1
      ring
    · simpa only [← neg_add,dvd_neg] using hv
    · refine ⟨z.r*k+z.s*h,?_⟩
      rw [he,numerator]
      linear_combination z.r*a.u*hk + z.s*b.u*hh

#print axioms composition_le
end CDHDLog.Divisor
