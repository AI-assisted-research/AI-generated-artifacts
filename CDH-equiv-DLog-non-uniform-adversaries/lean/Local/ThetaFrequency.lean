import ThetaFactor

/-! The Fourier coefficients in a fixed residue class are proportional. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate


def mode (n : ℕ) (m : Z) := castZ m + (n:ℝ) • eps

@[simp] theorem mode_one (m : Z) : mode 1 m = castZ m + eps := by simp [mode]

theorem mode_shift (n : ℕ) (m k : Z) :
    mode n (m+n • k) = mode n m + (n:ℝ) • castZ k := by
  simp only [mode,map_add,map_nsmul,Nat.cast_smul_eq_nsmul]; abel

theorem mode_char (a : ℤ) (n : ℕ) (m l : Z) :
    phase (2*pair (a:ℝ) (mode n m) (castZ l)) = phase (pair a d l : ℤ) ^ n := by
  rw [← phase_nmul,mode,pair_add,pair_smul,eps_pair,cast_pair,pair_d_cast]
  convert phase_shift ((n:ℝ) * (pair a d l : ℤ)) (pair a m l) using 2
  ring

variable {p : ℕ} [Fact p.Prime] {a b : ℤ} (c : CMRoots p a b)

def freq (n : ℕ) (m : Z) (f : Plane → ℂ) (z : Plane) :=
  ray (-2*lin c (mode n m) z) * raw c n f z

def coef (n : ℕ) (m : Z) (f : Plane → ℂ) :=
  avg (fun q => freq c n m f (hor c q))

theorem freq_hor (n : ℕ) (m : Z) (f : Plane → ℂ) (q : R2) :
    freq c n m f (hor c q) = phase (-2*pair (a:ℝ) (mode n m) q) * f (hor c q) := by
  simp [freq,phase,raw]

theorem freq_shift (n : ℕ) (m : Z) (f : Plane → ℂ) (z : Plane) (q : R2) :
    freq c n m f (z+hor c q) = ray (-2*lin c (castZ m) z) *
    (phase (-2*pair (a:ℝ) (castZ m) q) * freq c n 0 f (z+hor c q)) := by
  unfold freq
  rw [← mul_assoc (phase _),← mul_assoc,phase,← ray_add,← ray_add]
  congr 2; simp [mode]; ring

variable {c} {f : Plane → ℂ} {n : ℕ}

theorem Level.freq_diff (hf : Level c n f) (m : Z) :
    Differentiable ℂ (freq c n m f) := by
  have hh : Differentiable ℂ (fun z => ray (-2*lin c (mode n m) z)) := by
    unfold ray lin; fun_prop
  exact hh.mul hf.hol.raw_diff

theorem Level.freq_h (hf : Level c n f) (m : Z) (z : Plane) (l : Z) :
    freq c n m f (z+axis c l) = freq c n m f z := by
  rw [freq,hf.raw_h,freq,← mode_char a n m,← mul_assoc,phase,← ray_add]
  congr 2; simp [axis]; ring

theorem Level.freq_v (hf : Level c n f) (m : Z) (z : Plane) (k : Z) :
    freq c n m f (z+vert c (castZ k)) =
    (ray (-2*tau c (mode n m) (castZ k)) *
      (phase (pair a d k : ℤ) * ray (-tau c (castZ k) (castZ k)))^n) *
      freq c n (m+n • k) f z := by
  rw [freq,hf.raw_v,freq,← mul_assoc,← mul_assoc,phase,
    ← ray_add,← ray_nmul,← ray_add,← ray_add,← ray_nmul,← ray_add,← ray_add]
  congr 2; rw [mode_shift]; simp; ring

theorem Level.mean_freq (hf : Level c n f) (m : Z) (z : Plane) :
    avg (fun q => freq c n m f (z+hor c q)) = coef c n m f := by
  simpa [coef] using avg_contour (hf.freq_diff m) (hf.freq_h m) 0 z

theorem Level.coef_zero (hf : Level c n f) {m : Z} (h : coef c n m f = 0) (k : Z) :
    coef c n (m+n • k) f = 0 := by
  rw [← hf.mean_freq m (vert c (castZ k))] at h
  simp_rw [add_comm (vert c (castZ k)),hf.freq_v] at h
  rw [avg_mul,mul_eq_zero] at h
  exact h.resolve_left (by simp)

theorem Level.unique (hf : Level c n f) (h : ∀ m, coef c n m f = 0)
    (z : Plane) : f z = 0 := by
  have hv := two_unique a (f := fun q => freq c n 0 f (z+hor c q))
    ((hf.freq_diff 0).continuous.comp
      (continuous_const.add (hor c).continuous_of_finiteDimensional))
    (fun q l => by rw [map_add,← add_assoc]; exact hf.freq_h 0 _ l)
  have hz := hv (fun l => by
    have he := (hf.mean_freq l z).trans (h l)
    conv_lhs at he => arg 1; ext q; rw [freq_shift]
    rw [avg_mul,mul_eq_zero] at he
    exact he.resolve_left (ray_ne _)) 0
  simpa [freq,raw] using hz

#print axioms Level.unique
end CDHDLog.HyperII.Series
