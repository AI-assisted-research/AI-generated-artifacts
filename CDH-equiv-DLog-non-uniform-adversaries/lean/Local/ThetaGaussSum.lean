import ThetaGaussPhase
import ThetaEigen

/-! The finite quadratic Gauss sum times its conjugate has size |b|.
The modulus may be composite and b may be negative. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

open Finset
variable {p : ℕ} [Fact p.Prime] {a b : ℤ}

theorem prime_coprime (hu : (b:ZMod p) ≠ 0) : b.natAbs.Coprime p := by
  rw [ne_eq,CharP.intCast_eq_zero_iff (ZMod p) p,Int.natCast_dvd] at hu
  exact ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hu).symm

theorem cyc_nonzero (hu : (b:ZMod p) ≠ 0) : b ≠ 0 := by
  intro h; exact hu (by rw [h]; simp)

def gauss (p : ℕ) (a b : ℤ) [NeZero b.natAbs] :=
  ∑ i : Cyc b, finiteTerm p a b (row i)

def gaussDual (p : ℕ) (a b : ℤ) [NeZero b.natAbs] :=
  ∑ i : Cyc b, (finiteTerm p a b (row i))⁻¹

def ratio (p : ℕ) (a b : ℤ) (j i : Cyc b) :=
  finiteTerm p a b (row (i+j)) / finiteTerm p a b (row i)

variable [NeZero b.natAbs]

theorem row_succ (a : ℤ) (i : Cyc b) : ∃ k, row (i+1) = row i + (1,0) + tr a b k := by
  obtain ⟨k,hk⟩ := (cyc_mod b ((i.val:ℤ)+1) (i+1).val).mp (by simp)
  refine ⟨(a*k,-k),?_⟩
  change (((i+1).val:ℤ), (0:ℤ)) =
    ((i.val:ℤ)+1 + -b * -k, (0:ℤ)+0+(a*k+a* -k))
  rw [neg_mul_neg]; congr 1
  · omega
  · ring

omit [Fact p.Prime] in
theorem ratio_eq (hp : Odd p) (ha : Odd a) (hb : b ≠ 0) (j i : Cyc b) :
    ratio p a b j i = finiteTerm p a b (row i + row j) / finiteTerm p a b (row i) := by
  obtain ⟨k,hk⟩ := row_add a i j
  rw [ratio,hk,finite_period hp ha hb]

omit [Fact p.Prime] in
theorem ratio_step (hp : Odd p) (ha : Odd a) (hb : b ≠ 0) (j i : Cyc b) :
    ratio p a b j (i+1) =
      phase (2*((((-(p:ℤ)*j.val : ℤ)) : ℝ)/b)) * ratio p a b j i := by
  obtain ⟨k,hk⟩ := row_succ a i
  rw [ratio_eq hp ha hb,ratio_eq hp ha hb,hk,add_right_comm _ (tr a b k),
    finite_period hp ha hb,finite_period hp ha hb,finiteTerm,finiteTerm,finiteTerm,
    finiteTerm,← phase_sub,← phase_sub,← phase_add,
    finite_cross p a b (row i+(1,0)) (row j),finite_cross p a b (row i) (row j),
    map_add,pair_add]
  have he : pair (a:ℝ) (castZ (1,0)) (trInv a b (castZ (row j))) = -((j.val:ℝ)/b) := by
    simp [pair,trInv,castZ,row]
  rw [he]; congr 1; push_cast; ring

theorem ratio_sum (hp : Odd p) (ha : Odd a) (hu : (b:ZMod p) ≠ 0) (j : Cyc b) (hj : j ≠ 0) :
    ∑ i, ratio p a b j i = 0 := by
  have hb := cyc_nonzero hu
  have he := Equiv.sum_comp (Equiv.addRight (1:Cyc b)) (ratio p a b j)
  simp only [Equiv.coe_addRight,ratio_step hp ha hb,← Finset.mul_sum] at he
  by_contra hn
  have h := (mul_right_cancel₀ hn (he.trans (one_mul _).symm))
  rw [phase_div_one hb,← Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_neg,
    Int.natAbs_natCast,Int.natAbs_natCast] at h
  have hz := (CharP.cast_eq_zero_iff (Cyc b) b.natAbs j.val).mpr
    ((prime_coprime hu).dvd_of_dvd_mul_left h)
  exact hj (by simpa using hz)

theorem gauss_product (hp : Odd p) (ha : Odd a) (hu : (b:ZMod p) ≠ 0) :
    gauss p a b * gaussDual p a b = (b.natAbs:ℂ) := by
  have he : gauss p a b * gaussDual p a b = ∑ i, ∑ j, ratio p a b j i := by
    rw [gaussDual,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [gauss,← Equiv.sum_comp (Equiv.addLeft i) (fun k => finiteTerm p a b (row k)),
      sum_mul]
    simp [ratio,div_eq_mul_inv]
  rw [he,sum_comm,sum_eq_single 0]
  · simp [ratio,finiteTerm,Cyc,ZMod.card]
  · exact fun j _ hj => ratio_sum hp ha hu j hj
  · simp

#print axioms gauss_product
end CDHDLog.HyperII.Series
