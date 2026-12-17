import ThetaTraceForm

/-! Cosets of the real trace endomorphism. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

abbrev Cyc (b : ℤ) := ZMod b.natAbs

def row {b : ℤ} (i : Cyc b) : Z := (i.val,0)
def index (a b : ℤ) (x : Cyc b × Z) := row x.1 + tr a b x.2

theorem cyc_mod (b i j : ℤ) :
    (i : Cyc b) = j ↔ b ∣ j-i := by
  rw [ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd,Int.natAbs_dvd]

theorem cyc_zero (b : ℤ) : (b:Cyc b) = 0 := by
  rw [CharP.intCast_eq_zero_iff (Cyc b) b.natAbs,Int.natAbs_dvd]

theorem index_bij (a b : ℤ) (hb : b ≠ 0) : Function.Bijective (index a b) := by
  have : NeZero b.natAbs := ⟨Int.natAbs_ne_zero.mpr hb⟩
  have he (z : Cyc b × Z) : ((index a b z).1 : Cyc b) = z.1 := by
    simp [index,row,tr,cyc_zero]
  constructor
  · rintro ⟨i,u⟩ ⟨j,v⟩ h
    have hij := (he (i,u)).symm.trans ((congrArg (fun z : Z => (z.1:Cyc b)) h).trans (he (j,v)))
    change i = j at hij
    subst j
    have ht : tr a b u = tr a b v := add_left_cancel h
    have h₂ : u.2 = v.2 := mul_left_cancel₀ (neg_ne_zero.mpr hb) (congrArg Prod.fst ht)
    have h₁ := congrArg Prod.snd ht
    simp [tr,h₂] at h₁
    rw [Prod.ext h₁ h₂]
  · rintro ⟨x,y⟩
    let i : Cyc b := x
    obtain ⟨k,hk⟩ := (cyc_mod b i.val x).mp (by simp [i])
    refine ⟨(i,(y+a*k,-k)),?_⟩
    change ((i.val:ℤ)+ -b * -k, (0:ℤ)+(y+a*k+a* -k)) = (x,y)
    rw [neg_mul_neg]; congr 1
    · omega
    · ring

def trInv (a b : ℤ) (r : R2) : R2 := (r.2+a*(r.1/b),-(r.1/b))

theorem trInv_right (a b : ℤ) (hb : b ≠ 0) (r : R2) :
    tr (a:ℝ) b (trInv a b r) = r := by
  have h : (b:ℝ) ≠ 0 := by exact_mod_cast hb
  ext <;> simp [tr,trInv]; field_simp

theorem trInv_left (a b : ℤ) (hb : b ≠ 0) (r : R2) :
    trInv a b (tr (a:ℝ) b r) = r := by
  have h : (b:ℝ) ≠ 0 := by exact_mod_cast hb
  ext <;> simp [tr,trInv] <;> field_simp
  ring

@[simp] theorem trInv_add (a b : ℤ) (r s : R2) :
    trInv a b (r+s) = trInv a b r + trInv a b s := by
  ext <;> simp [trInv] <;> ring

def center (a b : ℤ) (m : Z) := trInv a b (mode 1 m)

theorem center_tr (a b : ℤ) (hb : b ≠ 0) (m : Z) :
    tr (a:ℝ) b (center a b m) = mode 1 m := trInv_right _ _ hb _

theorem center_coset (a b : ℤ) (hb : b ≠ 0) (m k : Z) :
    center a b (m+tr a b k) = center a b m + castZ k := by
  rw [center,center,mode_one,mode_one,map_add,add_right_comm,← cast_tr,
    trInv_add,trInv_left a b hb]

theorem row_add {b : ℤ} [NeZero b.natAbs] (a : ℤ) (i j : Cyc b) :
    ∃ k, row (i+j) = row i + row j + tr a b k := by
  obtain ⟨k,hk⟩ := (cyc_mod b ((i.val:ℤ)+j.val) (i+j).val).mp (by simp)
  refine ⟨(a*k,-k),?_⟩
  change (((i+j).val:ℤ), (0:ℤ)) =
    ((i.val:ℤ)+j.val + -b * -k, (0:ℤ)+0+(a*k+a* -k))
  rw [neg_mul_neg]; congr 1
  · omega
  · ring

#print axioms index_bij
end CDHDLog.HyperII.Series
