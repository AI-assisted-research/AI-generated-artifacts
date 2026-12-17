import IdealBasis
import PairReduction

/-! Termination of Cantor reduction with no restriction on the degree of
the input ideal. Every nonzero ideal class has a reduced representative. -/
noncomputable section
namespace CDHDLog.Divisor
open Polynomial Machine.CantorCode
variable {p : ℕ} [Fact p.Prime] {f : Pol p}

theorem reduce_total (hf : f.natDegree = 5) (u v : Pol p)
    (hu : u.Monic) (hv : v.degree < u.degree) (hd : u ∣ f-v^2) :
    ∃ a : Reduced f, Reduce f u v a := by
  by_cases h : u.natDegree ≤ 2
  · exact ⟨⟨u,v,hu,h,hv,hd⟩,Reduce.done (f := f) ⟨u,v,hu,h,hv,hd⟩⟩
  let w := (f-v^2)/u
  have hw : u*w = f-v^2 := EuclideanDomain.mul_div_cancel' hu.ne_zero hd
  have hn : w ≠ 0 := by
    intro he
    rw [he,mul_zero] at hw
    have hh := congrArg natDegree (sub_eq_zero.mp hw.symm)
    rw [hf,natDegree_pow] at hh
    omega
  have hm := monic_normalize hn
  have hsmall : (normalize w).natDegree < u.natDegree := by
    have hh := natDegree_sub_le f (v^2)
    rw [← hw,natDegree_mul hu.ne_zero hn,hf,natDegree_pow] at hh
    have hlt : v.natDegree < u.natDegree := by
      by_cases he : v = 0
      · simp [he]; omega
      rw [degree_eq_natDegree he,degree_eq_natDegree hu.ne_zero] at hv
      exact WithBot.coe_lt_coe.mp hv
    rw [natDegree_normalize]
    omega
  have hd' : normalize w ∣ f - (-v % normalize w)^2 := by
    apply mod_divisor
    rw [neg_sq,←hw]
    exact (normalize_associated w).dvd.trans (dvd_mul_left _ _)
  obtain ⟨a,ha⟩ := reduce_total hf _ _ hm (degree_mod_lt _ hm.ne_zero) hd'
  exact ⟨a,.step (lt_of_not_ge h) hd (normalize_associated w) hm ha⟩
termination_by u.natDegree
decreasing_by exact hsmall

theorem reduced_rep (hp : 2 < p) (hf : f.natDegree = 5) (hs : Squarefree f)
    {I : Ideal (Coord f)} (hi : I ≠ ⊥) : ∃ a : Reduced f, Same I (rep a) := by
  let := domain hf
  obtain ⟨b,u,v,hb,hu,hd,rfl⟩ := basis hf hi
  obtain ⟨a,ha⟩ := reduce_total hf u (v%u) hu (degree_mod_lt _ hu.ne_zero) (mod_divisor hd)
  have he := reduction_same hp hf hs ha hu
  rw [mod_id hd] at he
  have hh := (Same.principal (f := f) (embed_ne hb)).right (pairId f u v)
  rw [one_mul] at hh
  exact ⟨a,hh.trans he⟩

#print axioms reduced_rep
end CDHDLog.Divisor
