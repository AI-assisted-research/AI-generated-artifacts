import ThetaEigen

/-! The orbit of the Frobenius pullback under the other subgroup. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

variable {p : ℕ} [Fact p.Prime] {a b : ℤ} (c : CMRoots p a b)

def orbit (f : Plane → ℂ) (i : Grid p) :=
  move c p (stepV c (rep i)) (fun x => f (frob c x))

@[simp] theorem orbit_zero (f : Plane → ℂ) :
    orbit c f 0 = (fun x => f (frob c x)) := by simp [orbit]

theorem move_nonzero {n : ℕ} (u : Plane) {f : Plane → ℂ} (hn : f ≠ 0) :
    move c n u f ≠ 0 := by
  intro h; apply hn; funext z
  have he := congrFun h (z-u)
  simpa [move] using he

theorem orbit_ne {f : Plane → ℂ} (hn : f ≠ 0) (i : Grid p) : orbit c f i ≠ 0 := by
  apply move_nonzero
  intro h; apply hn; funext x
  obtain ⟨z,rfl⟩ := frob_onto c x
  exact congrFun h z

variable {c} {f : Plane → ℂ}

theorem Level.fixedF (hf : Level c 1 f) (l : Z) :
    move c p (stepF c l) (fun x => f (frob c x)) = (fun x => f (frob c x)) := by
  funext z
  rw [move,← phase_nmul,← form_f,map_add,stepF_f,hf.period,pow_one,sign_double,
    mul_one,form_swap,phase_neg,inv_mul_cancel_left₀ (phase_ne _)]

theorem Level.fixedV (hf : Level c 1 f) (l : Z) :
    move c p (stepV c l) (fun x => f (versch c x)) = (fun x => f (versch c x)) := by
  funext z
  rw [move,← phase_nmul,← form_v,map_add,stepV_v,hf.period,pow_one,sign_double,
    mul_one,form_swap,phase_neg,inv_mul_cancel_left₀ (phase_ne _)]

theorem Level.orbit_level (hf : Level c 1 f) (hp : Odd p) (ha : Odd a) (hb : Odd b)
    (i : Grid p) : Level c p (orbit c f i) :=
  (hf.pullF hp ha hb).translate (stepV_period c _)

theorem Level.eigen_orbit (hf : Level c 1 f) (l : Z) (i : Grid p) (x : Plane) :
    move c p (stepF c l) (orbit c f i) x = eigen c i l * orbit c f i x := by
  rw [orbit,move_swap,hf.fixedF]; rfl

theorem Level.step_congr {m k : Z} (hf : Level c p f) (he : residue p m = residue p k) :
    move c p (stepV c m) f = move c p (stepV c k) f := by
  obtain ⟨u,rfl⟩ := res_eq.mp he
  funext x
  have h := move_move c p (stepV c m) (stepV c (p • u)) f x
  rw [stepV_iso,phase_zero,one_pow,one_mul] at h
  rw [stepV_add,← h,stepV_p]
  have hv : move c p (lat c (2 • verL u)) f = f := by
    funext z; rw [hf.act,sign_double,one_pow,one_mul]
  rw [hv]

theorem Level.shift_orbit (hf : Level c 1 f) (hp : Odd p) (ha : Odd a) (hb : Odd b)
    (j i : Grid p) :
    move c p (stepV c (rep j)) (orbit c f i) = orbit c f (i+j) := by
  funext z
  rw [orbit,move_move,stepV_iso,phase_zero,one_pow,one_mul,← stepV_add,orbit]
  rw [(hf.pullF hp ha hb).step_congr (k := rep (i+j)) (by simp [add_comm])]

theorem Level.neg_orbit (hf : Level c 1 f) (hp : Odd p) (ha : Odd a) (hb : Odd b)
    (ho : ∀ x, f (-x) = -f x) (i : Grid p) (x : Plane) :
    orbit c f (-i) x = -orbit c f i (-x) := by
  rw [orbit,(hf.pullF hp ha hb).step_congr (k := -rep i) (by simp),stepV_neg,
    move,orbit,move,form_neg,form_neg',show -x+stepV c (rep i) = -(x+ -stepV c (rep i)) by abel,
    map_neg,ho,mul_neg,neg_neg]

#print axioms Level.shift_orbit
end CDHDLog.HyperII.Series
