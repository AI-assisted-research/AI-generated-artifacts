import ThetaGaussian
import ThetaSplit

/-! The second iterate of the period action and its Gaussian form. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

open Complex MeasureTheory

@[simp] theorem tr_add {R : Type} [CommRing R] (a b : R) (u v : Pair R) :
    tr a b (u+v) = tr a b u + tr a b v := by
  ext <;> simp [tr] <;> ring

@[simp] theorem tr_smul {R : Type} [CommRing R] (a b t : R) (u : Pair R) :
    tr a b (t • u) = t • tr a b u := by ext <;> simp [tr] <;> ring

theorem ev_tr {t s : ℝ} {a b : ℤ} (h : t+s = a) (h' : t*s = b) (r : R2) :
    ev t (tr (a:ℝ) b r) = t*ev t r := by
  rw [← h,← h']; simp [ev,tr]; ring

theorem cm_sq {x : ℂ} {t : ℝ} {p : ℕ} (ht : x + conj x = t)
    (hx : x * conj x = p) : x^2 = (t:ℂ)*x - p := by
  rw [← ht,← hx]; ring

variable {p : ℕ} [Fact p.Prime] {a b : ℤ} (c : CMRoots p a b)

theorem left_add : (c.x:ℂ) + conj (c.x:ℂ) = left c := Complex.add_conj _
theorem right_add : (c.u:ℂ) + conj (c.u:ℂ) = right c := Complex.add_conj _
theorem trace_sum : left c + right c = a := (Lattice.traces c).1
theorem trace_prod : left c * right c = b := (Lattice.traces c).2.1
theorem gap_eq : gap c = left c - right c := rfl
theorem eval_l (r : R2) : ev (left c) (tr (a:ℝ) b r) = left c * ev (left c) r :=
  ev_tr (trace_sum c) (trace_prod c) _
theorem eval_r (r : R2) : ev (right c) (tr (a:ℝ) b r) = right c * ev (right c) r :=
  ev_tr ((add_comm _ _).trans (trace_sum c)) ((mul_comm _ _).trans (trace_prod c)) _

theorem vert_f (r : R2) : frob c (vert c r) =
    loc c ((-(p:ℝ)) • r,tr (a:ℝ) b r) := by
  rw [loc_def,map_smul]
  apply Prod.ext
  · simp [vert,hor,frob,eval_l,Complex.real_smul]
    linear_combination Complex.ofReal (ev (left c) r) * cm_sq (left_add c) c.complex.xy
  · simp [vert,hor,frob,eval_r,Complex.real_smul]
    linear_combination Complex.ofReal (ev (right c) r) * cm_sq (right_add c) c.complex.uv

theorem vert_v (r : R2) : versch c (vert c r) = hor c ((p:ℝ) • r) := by
  rw [vert,vf,map_smul,Nat.cast_smul_eq_nsmul]

def arch (w : R2) := ray (tau c (tr (a:ℝ) b w) (tr (a:ℝ) b w) -
  (p:ℂ)*Complex.ofReal (pair (a:ℝ) (tr (a:ℝ) b w) w + pair (a:ℝ) d w))

theorem arch_split (w : R2) : arch c w =
    part p (left c / gap c) c.x (ev (left c) w) *
    part p (-(right c) / gap c) c.u (ev (right c) w) := by
  have h (r : R2) : pair (a:ℝ) r w =
      (ev (left c) r * ev (left c) w - ev (right c) r * ev (right c) w) / gap c := by
    rw [ev_diff,mul_div_cancel_left₀ _ (gap_pos c).ne']
  have he (t : ℝ) : ev t d = t := by simp [d,ev]
  rw [arch,tau_def,h,h d,eval_l,eval_r,he,he,part,part,bell,bell,← ray_add]
  congr 1; push_cast
  rw [cm_sq (left_add c) c.complex.xy,cm_sq (right_add c) c.complex.uv]
  ring

theorem part_pos {t : ℝ} {x : ℂ} (ht : 2*x.re = t)
    (h : t ≠ 0) {g : ℝ} (hg : 0 < g) (hx : 0 < x.im) :
    0 < (Complex.ofReal (t/g)*x^2).im := by
  have he : (Complex.ofReal (t/g)*x^2).im = t^2*x.im/g := by
    rw [← ht]; simp [sq,Complex.mul_im]; ring
  rw [he]; positivity

theorem part_pos' {t : ℝ} {x : ℂ} (ht : 2*x.re = t)
    (h : t ≠ 0) {g : ℝ} (hg : 0 < g) (hx : x.im < 0) :
    0 < (Complex.ofReal (-t/g)*x^2).im := by
  have he : (Complex.ofReal (-t/g)*x^2).im = t^2*(-x.im)/g := by
    rw [← ht]; simp [sq,Complex.mul_im]; ring
  rw [he]; have := neg_pos.mpr hx; positivity

theorem traces_ne (hb : b ≠ 0) : left c ≠ 0 ∧ right c ≠ 0 := by
  exact mul_ne_zero_iff.mp (by rw [trace_prod]; exact_mod_cast hb)

#print axioms arch_split
end CDHDLog.HyperII.Series
