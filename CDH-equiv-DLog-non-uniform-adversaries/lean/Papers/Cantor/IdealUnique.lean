import PairReduction

/-! A principal factor between two reduced ideals must have no y term.
The norm of a possible generator has degree at most four, while every
element with a y term has norm degree at least five. -/
noncomputable section
namespace CDHDLog.Divisor
open Polynomial
variable {p : ℕ} [Fact p.Prime] {f : Pol p} {a b : Reduced f}

theorem scalar_dvd {r s : Pol p} (he : line (embed f r) * rep a = line (embed f s) * rep b) :
    r ∣ s := by
  have hm : embed f s * Yminus f b.v ∈ line (embed f r) * rep a := by
    rw [he]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (second _ _ _)
  obtain ⟨z,_,hz⟩ := Ideal.mem_span_singleton_mul.mp hm
  exact ⟨z.im,by simpa [Yminus] using (congrArg QuadraticAlgebra.im hz).symm⟩

theorem scalar_cancel [IsDomain (Coord f)] {r s : Pol p} (hr : r ≠ 0)
    (he : line (embed f r) * rep a = line (embed f s) * rep b) : a = b := by
  have hs : Associated r s := associated_of_dvd_dvd (scalar_dvd he) (scalar_dvd he.symm)
  have hl : line (embed f r) = line (embed f s) :=
    Ideal.span_singleton_eq_span_singleton.mpr (Associated.map _ hs)
  rw [← hl] at he
  exact eq_of_rep ((Ideal.span_singleton_mul_right_inj (embed_ne hr)).mp he)

theorem rep_size (hp : 2 < p) (hs : Squarefree f) (a : Reduced f) :
    sizeId (rep a) = line (embed f a.u) := size_pair hp hs a.divisor

theorem bar_size (hp : 2 < p) (hs : Squarefree f) (a : Reduced f) :
    sizeId (bar (rep a)) = line (embed f a.u) := by
  rw [rep,bar_pair]
  exact size_pair hp hs (by rw [neg_sq]; exact a.divisor)

theorem unique (hp : 2 < p) (hf : f.natDegree = 5) (hs : Squarefree f)
    (he : Same (rep a) (rep b)) : a = b := by
  let := domain hf
  have h₁ := he.right (bar (rep b))
  have hb : rep b * bar (rep b) = line (embed f b.u) := rep_size hp hs b
  rw [hb] at h₁
  obtain ⟨z,hz,hz'⟩ := (h₁.trans (Same.principal (embed_ne b.monic.ne_zero))).is_line
  have hn := congrArg sizeId hz'
  rw [size_mul,rep_size hp hs,bar_size hp hs,size_line,← line_mul,← map_mul] at hn
  have hd : QuadraticAlgebra.norm z ∣ a.u*b.u :=
    embed_dvd.mp (Ideal.span_singleton_eq_span_singleton.mp hn).symm.dvd
  have hdeg := natDegree_le_of_dvd hd (mul_ne_zero a.monic.ne_zero b.monic.ne_zero)
  have hi : z.im = 0 := by
    by_contra h
    have := norm_degree hf h
    have hm := natDegree_mul_le (p:=a.u) (q:=b.u)
    have := a.small
    have := b.small
    omega
  have hreal : z = embed f z.re := QuadraticAlgebra.ext rfl hi
  apply scalar_cancel (r:=b.u) (s:=z.re) b.monic.ne_zero
  rw [← hreal,← hz',← hb]
  ac_rfl

#print axioms unique
end CDHDLog.Divisor
