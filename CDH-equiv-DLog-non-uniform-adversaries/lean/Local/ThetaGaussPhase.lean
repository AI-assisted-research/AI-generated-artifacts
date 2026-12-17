import ThetaCosets

/-! The finite phase left after completing the square. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

def finiteArg (p : ℕ) (a b : ℤ) (m : Z) :=
  (p:ℝ)*pair (a:ℝ) (mode 1 m) (center a b m) +
    pair (a:ℝ) d (mode 1 m) + (p:ℝ)*pair (a:ℝ) d (center a b m)

def finiteTerm (p : ℕ) (a b : ℤ) (m : Z) := phase (finiteArg p a b m)

def jump (p : ℕ) (a b : ℤ) (m k : Z) :=
  (p:ℤ)*(2*pair a m k + pair a d k + pair a (tr a b k) k) +
    pair a d (tr a b k) + (p:ℤ)*pair a d k

theorem jump_even {p : ℕ} {a : ℤ} (hp : Odd p) (ha : Odd a) (b : ℤ) (m k : Z) :
    (jump p a b m k : ZMod 2) = 0 := by
  simp only [jump,pair,tr,d]; push_cast
  rw [hp.natCast_zmod_two,ha.intCast_zmod_two]
  generalize (m.1:ZMod 2) = s
  generalize (m.2:ZMod 2) = t
  generalize (k.1:ZMod 2) = u
  generalize (k.2:ZMod 2) = v
  generalize (b:ZMod 2) = w
  revert s t u v w
  decide

theorem finite_shift (p : ℕ) (a b : ℤ) (hb : b ≠ 0) (m k : Z) :
    finiteArg p a b (m+tr a b k) = finiteArg p a b m + jump p a b m k := by
  have he : pair (a:ℝ) (castZ (tr a b k)) (center a b m) =
      pair (a:ℝ) (mode 1 m) (castZ k) := by
    rw [← cast_tr,pair_tr,center_tr a b hb,pair_swap]
  have hm : mode 1 (m+tr a b k) = mode 1 m + castZ (tr a b k) := by
    simp only [mode_one,map_add]; abel
  simp only [finiteArg,hm,center_coset a b hb,pair_add,pair_add',he,cast_pair,pair_d_cast]
  rw [mode_one,pair_add (a:ℝ) (castZ m) eps (castZ k),eps_pair,pair_d_cast,cast_pair]
  unfold jump; push_cast; ring

theorem finite_period {p : ℕ} {a b : ℤ} (hp : Odd p) (ha : Odd a) (hb : b ≠ 0)
    (m k : Z) : finiteTerm p a b (m+tr a b k) = finiteTerm p a b m := by
  have h := jump_even hp ha b m k
  rw [← Int.cast_zero (R:=ZMod 2)] at h
  rw [finiteTerm,finiteTerm,finite_shift _ _ _ hb,phase_add,phase_int_congr h]
  simp

theorem finite_rational (p : ℕ) (a b : ℤ) (m : Z) :
    ∃ r : ℚ, finiteArg p a b m = (r:ℝ) := by
  let n : Pair ℚ := (m.1,(m.2:ℚ)+1/2)
  let w : Pair ℚ := (n.2+a*(n.1/b),-(n.1/b))
  refine ⟨(p:ℚ)*pair (a:ℚ) n w + pair (a:ℚ) d n + (p:ℚ)*pair (a:ℚ) d w,?_⟩
  simp [finiteArg,center,trInv,pair,d,eps,castZ,n,w]

theorem finite_cross (p : ℕ) (a b : ℤ) (m n : Z) :
    finiteArg p a b (m+n) =
      finiteArg p a b m + finiteArg p a b n - finiteArg p a b 0 +
      2 * ((p:ℝ) * pair (a:ℝ) (castZ m) (trInv a b (castZ n))) := by
  have h : pair (a:ℝ) (castZ n) (trInv a b (castZ m)) =
      pair (a:ℝ) (castZ m) (trInv a b (castZ n)) := by
    simp [pair,trInv]; ring
  simp only [finiteArg,center,mode_one,map_add,map_zero,zero_add,trInv_add,pair_add,pair_add',h]
  ring

#print axioms finite_period
end CDHDLog.HyperII.Series
