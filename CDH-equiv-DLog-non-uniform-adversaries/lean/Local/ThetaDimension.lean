import ThetaFrequency

/-! A level n section is determined by n² Fourier coefficients. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

open MeasureTheory

abbrev Grid (n : ℕ) := Pair (ZMod n)

def residue (n : ℕ) : Z →+ Grid n where
  toFun m := (m.1,m.2)
  map_zero' := by simp
  map_add' _ _ := by simp

def rep {n : ℕ} (u : Grid n) : Z := (u.1.val,u.2.val)

@[simp] theorem grid_card (n : ℕ) [NeZero n] : Fintype.card (Grid n) = n^2 := by
  simp [Grid,Pair,sq,ZMod.card]

@[simp] theorem res_rep {n : ℕ} [NeZero n] (u : Grid n) : residue n (rep u) = u := by
  simp [residue,rep]

@[simp] theorem rep_zero {n : ℕ} : rep (0 : Grid n) = 0 := by simp [rep]

theorem res_eq {n : ℕ} {u v : Z} :
    residue n u = residue n v ↔ ∃ k : Z, v = u + n • k := by
  simp only [residue,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Prod.mk.injEq,
    ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd]
  constructor
  · rintro ⟨⟨s,hs⟩,⟨t,ht⟩⟩
    exact ⟨(s,t),by ext <;> simp [sub_eq_iff_eq_add'.mp hs,sub_eq_iff_eq_add'.mp ht]⟩
  · rintro ⟨k,rfl⟩; simp

theorem grid_decomp (n : ℕ) [NeZero n] (m : Z) :
    ∃ k : Z, m = rep (residue n m) + n • k := res_eq.mp (res_rep _)

variable {p : ℕ} [Fact p.Prime] {a b : ℤ} (c : CMRoots p a b)

def sections (n : ℕ) : Submodule ℂ (Plane → ℂ) where
  carrier := {f | Level c n f}
  zero_mem' := by
    constructor
    · simp [Hol]
    · simp
  add_mem' {f g} hf hg := by
    change Level c n f at hf
    change Level c n g at hg
    constructor
    · apply hol_of_eq (Differentiable.add hf.hol hg.hol)
      intro z; simp [mul_add]
    · intro z l; simp [hf.period,hg.period,mul_add]
  smul_mem' u _ hf := Level.smul hf u

@[simp] theorem in_sections {n : ℕ} {f : Plane → ℂ} : f ∈ sections c n ↔ Level c n f := Iff.rfl

theorem freq_cont {n : ℕ} (f : sections c n) (m : Z) :
    Continuous (fun q => freq c n m f.val (hor c q)) :=
  ((in_sections c |>.mp f.property).freq_diff m).continuous.comp
    (hor c).continuous_of_finiteDimensional

def samples (n : ℕ) : sections c n →ₗ[ℂ] (Grid n → ℂ) where
  toFun f u := coef c n (rep u) f.val
  map_add' f g := by
    funext u
    change coef c n (rep u) (f.val + g.val) = _ + _
    unfold coef avg
    rw [← integral_add (box_int (freq_cont c f (rep u))) (box_int (freq_cont c g (rep u)))]
    simp [freq,raw,mul_add]
  map_smul' t f := by
    funext u
    change coef c n (rep u) (t • f.val) = t * coef c n (rep u) f.val
    rw [coef,coef,← avg_mul]
    congr 1; funext x; simp [freq,raw]; ring

theorem samples_inj (n : ℕ) [NeZero n] : Function.Injective (samples c n) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro f h
  have hf : Level c n f.val := f.property
  apply Subtype.ext; funext z; apply hf.unique _ z
  intro m
  obtain ⟨k,hk⟩ := grid_decomp n m
  rw [hk]
  exact hf.coef_zero (congrFun h (residue n m)) k

instance finite_sections (n : ℕ) [NeZero n] : Module.Finite ℂ (sections c n) :=
  Module.Finite.of_injective _ (samples_inj c n)

theorem dim_sections (n : ℕ) [NeZero n] : Module.finrank ℂ (sections c n) ≤ n^2 := by
  simpa only [Module.finrank_pi,grid_card] using
    LinearMap.finrank_le_finrank_of_injective (samples_inj c n)

variable {c} {f g : Plane → ℂ}

theorem Level.unique_one (hf : Level c 1 f) (hg : Level c 1 g)
    (h : coef c 1 0 f = coef c 1 0 g) : f = g := by
  have he : samples c 1 ⟨f,hf⟩ = samples c 1 ⟨g,hg⟩ := by
    funext u
    rw [Subsingleton.elim u 0]
    change coef c 1 (rep (0:Grid 1)) f = coef c 1 (rep (0:Grid 1)) g
    rwa [rep_zero]
  exact congrArg Subtype.val (samples_inj c 1 he)

theorem Level.proportional (hf : Level c 1 f) (hg : Level c 1 g) (hn : f ≠ 0) :
    ∃ u : ℂ, ∀ z, g z = u * f z := by
  have h : coef c 1 0 f ≠ 0 := by
    intro hz
    apply hn; apply hf.unique_one (g := 0) ((sections c 1).zero_mem)
    simpa [coef,freq,raw,avg_zero] using hz
  let t := coef c 1 0 g / coef c 1 0 f
  refine ⟨t,congrFun (hg.unique_one (hf.smul t) ?_)⟩
  have he := congrFun (map_smul (samples c 1) t (⟨f,hf⟩ : sections c 1)) 0
  change coef c 1 (rep (0:Grid 1)) (fun z => t * f z) = t * coef c 1 (rep (0:Grid 1)) f at he
  rw [rep_zero] at he
  rw [he,div_mul_cancel₀ _ h]

#print axioms dim_sections
#print axioms Level.proportional
end CDHDLog.HyperII.Series
