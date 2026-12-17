import ThetaMinimum

/-! Any two positive-level sections of equal degree have a common zero.
Only the norms need to be periodic, so arbitrary translates are allowed. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

open Set
variable {p : ℕ} [Fact p.Prime] {a b : ℤ} (c : CMRoots p a b)

theorem torus_min {g : Plane → ℝ} (hc : Continuous g)
    (hp : ∀ z l, g (z+lat c l) = g z) : ∃ z, ∀ w, g z ≤ g w := by
  have he (v : Block ℝ) : ∃ u ∈ Icc (0:Block ℝ) 1, ∃ l : Lat, u + castL l = v := by
    obtain ⟨⟨x,y⟩,s,t⟩ := v
    refine ⟨((Int.fract x,Int.fract y),(Int.fract s,Int.fract t)),?_,
      ((⌊x⌋,⌊y⌋),(⌊s⌋,⌊t⌋)),?_⟩
    · simp [Set.mem_Icc,Prod.le_def,Int.fract_nonneg,(Int.fract_lt_one _).le]
    · ext <;> simp [castL,castZ,Int.fract_add_floor]
  have hs : (Icc (0:Block ℝ) 1).Nonempty := nonempty_Icc.mpr zero_le_one
  obtain ⟨u,_,hu⟩ := isCompact_Icc.exists_isMinOn hs
    (hc.comp (loc c).continuous_of_finiteDimensional).continuousOn
  refine ⟨loc c u,fun w => ?_⟩
  obtain ⟨v,rfl⟩ := (loc_bijective c).surjective w
  obtain ⟨v',hv,l,rfl⟩ := he v
  rw [map_add,show loc c (castL l) = lat c l from rfl,hp]
  exact hu hv

theorem herm_smul (t : ℂ) (v : Plane) :
    (hermitian c (t • v) (t • v)).re = ‖t‖^2 * (hermitian c v v).re := by
  rw [hermitian_linear,← hermitian_star c (t • v) v,hermitian_linear,
    map_mul,hermitian_star,← mul_assoc,Complex.mul_conj,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.normSq_eq_norm_sq]

theorem wt_lower (n : ℕ) (t : ℂ) (v : Plane) :
    (n*π*(hermitian c v v).re)*‖t‖^2+1 ≤ ‖wt c (t • v) ^ n‖^2 := by
  rw [norm_pow,wt_norm,herm_smul,← Real.exp_nat_mul,← Real.exp_nat_mul]
  convert Real.add_one_le_exp ((n*π*(hermitian c v v).re)*‖t‖^2) using 2
  push_cast; ring

theorem norm_move (n : ℕ) (z x : Plane) (f : Plane → ℂ) :
    ‖move c n z f x‖ = ‖f (x+z)‖ := by simp [move]

variable {c} {f g : Plane → ℂ} {n : ℕ}

theorem Level.norm_period (hf : Level c n f) (z : Plane) (l : Lat) :
    ‖f (z+lat c l)‖ = ‖f z‖ := by simp [hf.period,sign]

theorem meet_aux (hn : 0 < n) (hf : Hol c n f) (hg : Hol c n g)
    (hp : ∀ z l, ‖f (z+lat c l)‖ = ‖f z‖)
    (hq : ∀ z l, ‖g (z+lat c l)‖ = ‖g z‖) : ∃ z, f z = 0 ∧ g z = 0 := by
  let S (x : Plane) := ‖f x‖^2 + ‖g x‖^2
  have hs : Continuous S := (hf.cont.norm.pow 2).add (hg.cont.norm.pow 2)
  obtain ⟨z,hz⟩ := torus_min c hs (by intro x l; simp [S,hp,hq])
  by_cases he : S z = 0
  · have hh := add_eq_zero_iff_of_nonneg (sq_nonneg ‖f z‖) (sq_nonneg ‖g z‖) |>.mp he
    exact ⟨z,by simpa using hh⟩
  have hpos : 0 < S z := lt_of_le_of_ne (by unfold S; positivity) (Ne.symm he)
  let F (u : Plane → ℂ) (x : Plane) := wt c x ^ n * move c n z u x
  have normF (u : Plane → ℂ) (x : Plane) :
      ‖F u x‖^2 = ‖wt c x ^ n‖^2 * ‖u (x+z)‖^2 := by
    unfold F
    rw [norm_mul,norm_move,mul_pow]
  have h₀ : ‖F f 0‖^2 + ‖F g 0‖^2 = S z := by simp [normF,S]
  exfalso
  apply no_min_pair (F := F f) (G := F g) (hf.translate z) (hg.translate z) (h₀.symm ▸ hpos)
  intro v hv
  have hH := hermitian_pos c v hv
  refine ⟨(n*π*(hermitian c v v).re)*S z,by positivity,fun t => ?_⟩
  rw [h₀,normF,normF,← mul_add]
  calc
    _ = ((n*π*(hermitian c v v).re)*‖t‖^2+1) * S z := by ring
    _ ≤ _ := mul_le_mul (wt_lower c n t v) (hz (t • v+z)) hpos.le (sq_nonneg _)

theorem Level.meet (hn : 0 < n) (hf : Level c n f) (hg : Level c n g) :
    ∃ z, f z = 0 ∧ g z = 0 :=
  meet_aux hn hf.hol hg.hol hf.norm_period hg.norm_period

theorem Level.meet_translate (hn : 0 < n) (hf : Level c n f) (hg : Level c n g) (t : Plane) :
    ∃ z, f z = 0 ∧ g (z+t) = 0 := by
  have h (z : Plane) (l : Lat) :
      ‖move c n t g (z+lat c l)‖ = ‖move c n t g z‖ := by
    rw [norm_move,norm_move,add_right_comm,hg.norm_period]
  obtain ⟨z,hz,he⟩ := meet_aux hn hf.hol (hg.hol.translate t) hf.norm_period h
  exact ⟨z,hz,(mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (phase_ne _))⟩

#print axioms Level.meet_translate
end CDHDLog.HyperII.Series
