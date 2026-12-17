import CantorTotal

/-! The affine coordinate ring for y² = f(x). Odd degree gives a domain
and forces every element of norm degree below five to be a polynomial. -/
noncomputable section
namespace CDHDLog.Divisor
open Polynomial
variable {p : ℕ} [Fact p.Prime] {f : Pol p}

abbrev Coord (f : Pol p) := QuadraticAlgebra (Pol p) f 0
abbrev embed (f : Pol p) := algebraMap (Pol p) (Coord f)
abbrev Yminus (f v : Pol p) : Coord f := ⟨-v,1⟩
abbrev line (x : Coord f) := Ideal.span ({x} : Set (Coord f))

@[simp] theorem embed_re (g : Pol p) : (embed f g).re = g := rfl
@[simp] theorem embed_im (g : Pol p) : (embed f g).im = 0 := rfl

theorem embed_ne {g : Pol p} (hg : g ≠ 0) : embed f g ≠ 0 := by
  intro h; exact hg (congrArg QuadraticAlgebra.re h)

theorem embed_dvd {a b : Pol p} : embed f a ∣ embed f b ↔ a ∣ b := by
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨z.re,?_⟩
    simpa using congrArg QuadraticAlgebra.re hz
  · exact map_dvd (embed f)

theorem norm_degree (hf : f.natDegree = 5) {z : Coord f} (hz : z.im ≠ 0) :
    5 ≤ (QuadraticAlgebra.norm z).natDegree := by
  have hn : f ≠ 0 := by intro h; simp [h] at hf
  have he : QuadraticAlgebra.norm z = z.re^2 - f*z.im^2 := by
    rw [QuadraticAlgebra.norm_def]; ring
  have hi : (f*z.im^2).natDegree = 5 + 2*z.im.natDegree := by
    rw [natDegree_mul hn (pow_ne_zero _ hz),hf,natDegree_pow]
  rw [he]
  rcases lt_or_gt_of_ne (show (z.re^2).natDegree ≠ (f*z.im^2).natDegree by
    rw [hi,natDegree_pow]; omega) with h|h
  · rw [natDegree_sub_eq_right_of_natDegree_lt h,hi]; omega
  · rw [natDegree_sub_eq_left_of_natDegree_lt h]; omega

theorem norm_ne (hf : f.natDegree = 5) {z : Coord f} (hz : z ≠ 0) :
    QuadraticAlgebra.norm z ≠ 0 := by
  intro h
  by_cases hi : z.im = 0
  · have hr : z.re = 0 := by
      simpa [QuadraticAlgebra.norm_def,hi] using h
    exact hz (QuadraticAlgebra.ext hr hi)
  · have := norm_degree hf hi
    simp [h] at this

theorem domain (hf : f.natDegree = 5) : IsDomain (Coord f) := by
  have : NoZeroDivisors (Coord f) := by
    constructor
    intro x y he
    by_contra! h
    have hh := norm_ne hf h.1
    have hy := norm_ne hf h.2
    have hz : QuadraticAlgebra.norm (x*y) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hh hy
    apply hz
    simp [he,QuadraticAlgebra.norm_def]
  exact NoZeroDivisors.to_isDomain _

#print axioms domain
end CDHDLog.Divisor
