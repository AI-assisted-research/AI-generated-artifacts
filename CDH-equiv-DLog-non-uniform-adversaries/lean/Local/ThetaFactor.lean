import ThetaTrivialize

/-! The two quasi-periods after trivializing the line bundle. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

variable {p : ℕ} [Fact p.Prime] {a b : ℤ} (c : CMRoots p a b)

def mult (l k : Z) (z : Plane) :=
  phase (pair a d (l+k) : ℤ) * ray (-tau c (castZ k) (castZ k) - 2*lin c (castZ k) z)

theorem twist_period (l k : Z) (z : Plane) :
    twist c (z+lat c (l,k)) * mult c l k z =
      phase (form c z (lat c (l,k))) * sign a (l,k) * twist c z := by
  obtain ⟨⟨q,r⟩,rfl⟩ := (loc_bijective c).surjective z
  change twist c (loc c (q,r)+loc c (castZ l,castZ k)) * _ =
    phase (form c (loc c (q,r)) (loc c (castZ l,castZ k))) * _ * _
  rw [← map_add,Prod.mk_add_mk,form_loc,twist_loc,twist_loc,mult,sign]
  simp only [phase,← ray_add,refinement,alt,lin_loc,pair_add,pair_add',cast_pair,
    tau_add,tau_add',tau_swap c r (castZ k),pair_swap (a:ℝ) q (castZ k),
    pair_swap a k l,Complex.ofReal_add,Complex.ofReal_sub]
  congr 1; push_cast; ring

variable {c} {f : Plane → ℂ} {n : ℕ}

theorem raw_period_iff :
    Level c n f ↔ Differentiable ℂ (raw c n f) ∧
      ∀ z l k, raw c n f (z+lat c (l,k)) = mult c l k z^n * raw c n f z := by
  have he (z : Plane) (l k : Z) :
      raw c n f (z+lat c (l,k)) = mult c l k z^n * raw c n f z ↔
      f (z+lat c (l,k)) =
        (phase (form c z (lat c (l,k))) * sign a (l,k))^n * f z := by
    rw [raw,raw,div_eq_iff (pow_ne_zero _ (twist_ne _ _))]
    apply iff_of_eq
    congr 1
    calc
      _ = (twist c (z+lat c (l,k)) * mult c l k z)^n * f z / twist c z^n := by
        rw [mul_pow]; ring
      _ = _ := by rw [twist_period,mul_pow]; field_simp
  constructor
  · intro h
    exact ⟨h.hol.raw_diff,fun z l k => (he z l k).mpr (h.period _ _)⟩
  · rintro ⟨hh,h⟩
    exact ⟨hol_of_raw hh,fun z ⟨l,k⟩ => (he z l k).mp (h z l k)⟩

theorem Level.raw_h (h : Level c n f) (z : Plane) (l : Z) :
    raw c n f (z+axis c l) = phase (pair a d l : ℤ)^n * raw c n f z := by
  simpa [lat_def,mult,axis] using (raw_period_iff.mp h).2 z l 0

theorem Level.raw_v (h : Level c n f) (z : Plane) (k : Z) :
    raw c n f (z+vert c (castZ k)) =
    (phase (pair a d k : ℤ) * ray (-tau c (castZ k) (castZ k) - 2*lin c (castZ k) z))^n *
      raw c n f z := by
  simpa [lat_def,mult] using (raw_period_iff.mp h).2 z 0 k

#print axioms raw_period_iff
end CDHDLog.HyperII.Series
