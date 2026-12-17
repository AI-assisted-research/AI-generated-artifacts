import ThetaContour
import ThetaLevel

/-! Complex and real forms of the factors in the theta series. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

theorem ray_neg (z : ℂ) : ray (-z) = (ray z)⁻¹ := by simp [ray,Complex.exp_neg]
theorem ray_nmul (n : ℕ) (z : ℂ) : ray (n*z) = ray z ^ n := by
  simp [ray,mul_assoc,Complex.exp_nat_mul]

@[simp] theorem pair_neg {R : Type} [CommRing R] (a : R) (u v : Pair R) :
    pair a (-u) v = -pair a u v := by simp [pair]; ring
@[simp] theorem pair_neg' {R : Type} [CommRing R] (a : R) (u v : Pair R) :
    pair a u (-v) = -pair a u v := by simp [pair]; ring
@[simp] theorem pair_smul {R : Type} [CommRing R] (a t : R) (u v : Pair R) :
    pair a (t • u) v = t * pair a u v := by simp [pair]; ring
@[simp] theorem pair_smul' {R : Type} [CommRing R] (a t : R) (u v : Pair R) :
    pair a u (t • v) = t * pair a u v := by simp [pair]; ring

def eps : R2 := (1/2:ℝ) • d

@[simp] theorem cast_d : castZ d = d := by simp [castZ,d]
@[simp] theorem eps_pair (a : ℝ) (v : R2) :
    pair a eps v = (1/2) * pair a d v := pair_smul _ _ _ _
@[simp] theorem pair_eps (a : ℝ) (v : R2) :
    pair a v eps = (1/2) * pair a v d := pair_smul' _ _ _ _
@[simp] theorem pair_d_cast (a : ℤ) (m : Z) :
    pair (a:ℝ) d (castZ m) = (pair a d m : ℤ) := by simpa using cast_pair a d m

variable {p : ℕ} [Fact p.Prime] {a b : ℤ} (c : CMRoots p a b)

def vert (r : R2) := frob c (hor c r)

@[simp] theorem vert_zero : vert c 0 = 0 := by simp [vert]
@[simp] theorem vert_add (r s : R2) : vert c (r+s) = vert c r + vert c s := by simp [vert]
@[simp] theorem vert_neg (r : R2) : vert c (-r) = -vert c r := by simp [vert]
@[simp] theorem vert_smul (t : ℝ) (r : R2) :
    vert c (t • r) = t • vert c r := by simp [vert]

theorem loc_def (q r : R2) : loc c (q,r) = hor c q + vert c r := rfl
theorem lat_def (l k : Z) : lat c (l,k) = hor c (castZ l) + vert c (castZ k) := rfl

def lin (r : R2) (z : Plane) : ℂ :=
  ((ev (left c) r:ℂ)*z.1 - (ev (right c) r:ℂ)*z.2) / (gap c:ℂ)

def tau (r k : R2) : ℂ := lin c r (vert c k)

@[simp] theorem lin_add (q r : R2) (z : Plane) :
    lin c (q+r) z = lin c q z + lin c r z := by simp [lin,ev]; ring
@[simp] theorem lin_add' (r : R2) (z w : Plane) :
    lin c r (z+w) = lin c r z + lin c r w := by simp [lin]; ring
@[simp] theorem lin_smul (u : ℝ) (r : R2) (z : Plane) :
    lin c (u • r) z = u * lin c r z := by simp [lin,ev]; ring
@[simp] theorem lin_neg (r : R2) (z : Plane) :
    lin c (-r) z = -lin c r z := by simp [lin,ev]; ring
@[simp] theorem lin_neg' (r : R2) (z : Plane) :
    lin c r (-z) = -lin c r z := by simp [lin]; ring
@[simp] theorem lin_zero (z : Plane) : lin c 0 z = 0 := by simp [lin,ev]
@[simp] theorem lin_zero' (r : R2) : lin c r 0 = 0 := by simp [lin]

theorem ev_diff (q r : R2) : ev (left c) q * ev (left c) r -
    ev (right c) q * ev (right c) r = gap c * pair (a:ℝ) q r := by
  have he : left c + right c = a := (Lattice.traces c).1
  rw [← he,show gap c = left c - right c from rfl]; unfold ev pair; ring

@[simp] theorem lin_hor (r q : R2) :
    lin c r (hor c q) = pair (a:ℝ) r q := by
  change (((ev (left c) r:ℂ)*ev (left c) q - (ev (right c) r:ℂ)*ev (right c) q) /
    (gap c:ℂ)) = _
  rw [← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_sub,ev_diff,
    Complex.ofReal_mul,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (gap_pos c).ne')]

theorem tau_def (r k : R2) : tau c r k =
    ((ev (left c) r:ℂ) * c.x * ev (left c) k -
    (ev (right c) r:ℂ) * c.u * ev (right c) k) / (gap c:ℂ) := by
  simp [tau,lin,vert,frob,hor,mul_assoc]

theorem tau_swap (r k : R2) : tau c r k = tau c k r := by
  rw [tau_def,tau_def]; ring

@[simp] theorem lin_vert (r k : R2) : lin c r (vert c k) = tau c r k := rfl
@[simp] theorem lin_loc (r q s : R2) : lin c r (loc c (q,s)) =
    Complex.ofReal (pair (a:ℝ) r q) + tau c r s := by simp [loc_def]
@[simp] theorem tau_add (r k t : R2) :
    tau c (r+k) t = tau c r t + tau c k t := lin_add _ _ _ _
@[simp] theorem tau_add' (r k t : R2) :
    tau c r (k+t) = tau c r k + tau c r t := by rw [tau_swap,tau_add,tau_swap c k,tau_swap c t]
@[simp] theorem tau_neg (r k : R2) : tau c (-r) k = -tau c r k := lin_neg _ _ _
@[simp] theorem tau_neg' (r k : R2) : tau c r (-k) = -tau c r k := by rw [tau_swap,tau_neg,tau_swap]
@[simp] theorem tau_zero (r : R2) : tau c 0 r = 0 := lin_zero _ _
@[simp] theorem tau_zero' (r : R2) : tau c r 0 = 0 := by rw [tau_swap,tau_zero]

#print axioms lin_hor
end CDHDLog.HyperII.Series
