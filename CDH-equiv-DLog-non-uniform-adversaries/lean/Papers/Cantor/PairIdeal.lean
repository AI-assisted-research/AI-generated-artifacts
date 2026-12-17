import QuinticRing

/-! The ideal of a polynomial pair is determined by one divisibility
condition, and determines each reduced pair uniquely. -/
noncomputable section
namespace CDHDLog.Divisor
open Polynomial
variable {p : ℕ} [Fact p.Prime] {f : Pol p}

def pairId (f u v : Pol p) := Ideal.span ({embed f u,Yminus f v} : Set (Coord f))
def rep (a : Reduced f) := pairId f a.u a.v

theorem first (f u v : Pol p) : embed f u ∈ pairId f u v :=
  Ideal.subset_span (by simp)

theorem second (f u v : Pol p) : Yminus f v ∈ pairId f u v :=
  Ideal.subset_span (by simp)

theorem contains {u v : Pol p} {z : Coord f} (hz : u ∣ z.re + z.im*v) :
    z ∈ pairId f u v := by
  obtain ⟨k,hk⟩ := hz
  apply Ideal.mem_span_pair.mpr
  refine ⟨embed f k,embed f z.im,?_⟩
  apply QuadraticAlgebra.ext <;> simp [Yminus]
  linear_combination -hk

theorem belongs {u v : Pol p} (hd : u ∣ f-v^2) (z : Coord f) :
    z ∈ pairId f u v ↔ u ∣ z.re+z.im*v := by
  refine ⟨?_,contains⟩
  intro hz
  obtain ⟨a,b,rfl⟩ := Ideal.mem_span_pair.mp hz
  obtain ⟨k,hk⟩ := hd
  refine ⟨a.re+a.im*v+b.im*k,?_⟩
  simp [Yminus]
  linear_combination b.im*hk

theorem mod_id {u v : Pol p} (hd : u ∣ f-v^2) : pairId f u (v%u) = pairId f u v := by
  ext z
  rw [belongs (Machine.CantorCode.mod_divisor hd),belongs hd,EuclideanDomain.mod_eq_sub_mul_div]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k+z.im*(v/u),by linear_combination hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨k-z.im*(v/u),by linear_combination hk⟩

theorem eq_of_rep {a b : Reduced f} (he : rep a = rep b) : a = b := by
  have ha := first f a.u a.v
  have hb := first f b.u b.v
  have hv := second f a.u a.v
  unfold rep at he
  rw [he,belongs b.divisor] at ha hv
  rw [← he,belongs a.divisor] at hb
  simp only [embed_re,embed_im,zero_mul,add_zero] at ha hb
  have hu := eq_of_monic_of_associated a.monic b.monic (associated_of_dvd_dvd hb ha)
  have he' : b.u ∣ b.v - a.v := by simpa [Yminus,sub_eq_neg_add] using hv
  have hd : (b.v-a.v).degree < b.u.degree :=
    (degree_sub_le _ _).trans_lt (max_lt b.lower (by rw [← hu]; exact a.lower))
  have hh : b.v-a.v = 0 := by
    by_contra hn
    exact hd.not_ge (degree_le_of_dvd he' hn)
  have heq := sub_eq_zero.mp hh
  cases a; cases b; cases hu; cases heq; rfl

#print axioms eq_of_rep
end CDHDLog.Divisor
