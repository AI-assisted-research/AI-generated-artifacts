import ThetaGaussSum
import ThetaArch
import ThetaUnfold

/-! Completing the square in the trace and unfolding the trace lattice. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

open MeasureTheory
variable {p : ℕ} [Fact p.Prime] {a b : ℤ} (c : CMRoots p a b)

def verticalFactor (r : R2) := charAt a p r * twist c (frob c (vert c r))

def summand (m : Z) (r : R2) :=
  verticalFactor c r * term c m (frob c (vert c r))

theorem summand_eq (m : Z) (r : R2) :
    summand c m r = ray
    (tau c (mode 1 m + tr (a:ℝ) b r) (mode 1 m + tr (a:ℝ) b r) +
      Complex.ofReal (pair (a:ℝ) d (mode 1 m) -
      (p:ℝ)*(2*pair (a:ℝ) (mode 1 m) r +
      pair (a:ℝ) (tr (a:ℝ) b r) r + pair (a:ℝ) d r))) := by
  rw [summand,verticalFactor,charAt,phase,vert_f,twist_loc,term,harm,
    ← ray_add,← ray_add,lin_loc,lin_loc,tau_add,tau_add',tau_add',
    tau_swap c (tr (a:ℝ) b r) (mode 1 m),pair_smul',pair_smul']
  congr 1; push_cast; ring

omit [Fact p.Prime] in
theorem complete_real (hb : b ≠ 0) (m : Z) (r : R2) :
    pair (a:ℝ) d (mode 1 m) -
      (p:ℝ)*(2*pair (a:ℝ) (mode 1 m) r +
      pair (a:ℝ) (tr (a:ℝ) b r) r + pair (a:ℝ) d r) =
    finiteArg p a b m -
      (p:ℝ)*(pair (a:ℝ) (tr (a:ℝ) b (r+center a b m)) (r+center a b m) +
      pair (a:ℝ) d (r+center a b m)) := by
  have he : pair (a:ℝ) (tr (a:ℝ) b r) (center a b m) =
      pair (a:ℝ) (mode 1 m) r := by rw [pair_tr,center_tr a b hb,pair_swap]
  simp only [tr_add,center_tr a b hb,pair_add,pair_add',he,finiteArg]
  ring

theorem complete (hb : b ≠ 0) (m : Z) (r : R2) :
    summand c m r = finiteTerm p a b m * arch c (r+center a b m) := by
  rw [summand_eq,complete_real hb,finiteTerm,phase,arch,← ray_add]
  rw [tr_add,center_tr a b hb,add_comm (tr (a:ℝ) b r)]
  congr 1; push_cast; ring

theorem row_sum (hp : Odd p) (ha : Odd a) (hb : b ≠ 0) (i : Cyc b) :
    HasSum (fun k : Z => avg (summand c (index a b (i,k))))
      (finiteTerm p a b (row i) * ∫ q, arch c q) := by
  have h := (boxes_shift (arch_eval c hb).1 (center a b (row i))).mul_left
    (finiteTerm p a b (row i))
  convert h using 1
  funext k
  unfold index; dsimp only
  rw [← avg_mul]; congr 1
  funext r
  rw [complete c hb,finite_period hp ha hb,center_coset _ _ hb]

def verticalMean (p : ℕ) {a b : ℤ} [Fact p.Prime] (c : CMRoots p a b) (f : Plane → ℂ) :=
  avg (fun q => charAt a p q * f (vert c q))

theorem mean_frob [NeZero b.natAbs] (hp : Odd p) (ha : Odd a) (hb : b ≠ 0) :
    verticalMean p c (fun x => theta c (frob c x)) = gauss p a b * ∫ q, arch c q := by
  have hc : Continuous (fun q => frob c (vert c q)) := by
    have H := (frob c).continuous_of_finiteDimensional
    exact H.comp (H.comp (hor c).continuous_of_finiteDimensional)
  have hv : Continuous (verticalFactor c) := by
    have ht : Continuous (twist c) := by
      unfold twist; apply Continuous.div
      · unfold sqExp; fun_prop
      · unfold wt hermitian; fun_prop
      · exact wt_ne c
    exact Continuous.mul (by unfold charAt phase ray pair; fun_prop) (ht.comp hc)
  let e := Equiv.ofBijective (index a b) (index_bij a b hb)
  simp only [verticalMean,theta,← mul_assoc]
  refine (avg_normal (term_normal c) (fun m => (term_diff c m).continuous) hc hv).trans ?_
  change ∑' m, avg (summand c m) = _
  rw [← e.tsum_eq (fun m => avg (summand c m)),gauss,Finset.sum_mul]
  exact coset_sum _ _ (row_sum c hp ha hb)

#print axioms mean_frob
end CDHDLog.HyperII.Series
