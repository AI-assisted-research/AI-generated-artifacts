import ThetaTorsion
import ThetaTraceUnit

/-! Working modulo periods, keeping representatives for the phase factors. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

variable {p : ℕ} [Fact p.Prime] {a b : ℤ} (c : CMRoots p a b)

def Rel (x y : Plane) := ∃ l, x = y + lat c l
def divPoint {n : ℕ} (u : Block (ZMod n)) :=
  divide n (lat c (rep u.1,rep u.2))

theorem divPoint_killed (n : ℕ) [NeZero n] (u : Block (ZMod n)) : Killed c n (divPoint c u) :=
  ⟨_,mul_divide (NeZero.ne n) _⟩

theorem node_mid (l : Lat) : Rel c (mid c l) (node c (parity l)) := by
  obtain ⟨u,hu⟩ := same_parity.mp (parity_lift (parity l)).symm
  exact ⟨u,by
    conv_lhs => rw [hu,mid_add,mid_double]
    rfl⟩

theorem node_sum (u w : T2) : Rel c (node c u + node c w) (node c (u+w)) := by
  simpa only [map_add,parity_lift,mid_add,node] using node_mid c (lift2 u+lift2 w)

theorem node_f (u : T2) : frob c (node c u) = mid c (forward (p:ℤ) a b (lift2 u)) := by
  rw [node,mid,mid,half,half,LinearMap.map_smul_of_tower,lat_f]
theorem node_v (u : T2) : versch c (node c u) = mid c (dual (p:ℤ) a b (lift2 u)) := by
  rw [node,mid,mid,half,half,LinearMap.map_smul_of_tower,lat_v]

variable {c} {x y z w : Plane} {n : ℕ}

@[refl] theorem Rel.refl (c : CMRoots p a b) (x : Plane) : Rel c x x := ⟨0,by simp⟩

@[symm] theorem Rel.symm (h : Rel c x y) : Rel c y x := by
  obtain ⟨l,rfl⟩ := h; exact ⟨-l,by simp⟩

theorem Rel.trans (h : Rel c x y) (h' : Rel c y z) : Rel c x z := by
  obtain ⟨l,rfl⟩ := h
  obtain ⟨k,rfl⟩ := h'
  exact ⟨k+l,by rw [map_add,add_assoc]⟩

theorem Rel.add (h : Rel c x y) (h' : Rel c z w) : Rel c (x+z) (y+w) := by
  obtain ⟨l,rfl⟩ := h
  obtain ⟨k,rfl⟩ := h'
  exact ⟨l+k,by rw [map_add]; abel⟩

theorem Rel.neg (h : Rel c x y) : Rel c (-x) (-y) := by
  obtain ⟨l,rfl⟩ := h; exact ⟨-l,by rw [map_neg]; abel⟩

theorem Rel.sub (h : Rel c x y) (h' : Rel c z w) : Rel c (x-z) (y-w) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem Killed.rep [NeZero n] (hx : Killed c n x) :
    ∃ u : Block (ZMod n), Rel c x (divPoint c u) := by
  obtain ⟨⟨l,k⟩,hl⟩ := hx
  obtain ⟨l',hl'⟩ := grid_decomp n l
  obtain ⟨k',hk'⟩ := grid_decomp n k
  refine ⟨(residue n l,residue n k),(l',k'),cancel_nsmul (NeZero.ne n) ?_⟩
  rw [hl,smul_add,divPoint,mul_divide (NeZero.ne n),← map_nsmul,← map_add]
  congr 1; exact Prod.ext hl' hk'

theorem Killed.max [NeZero n] {D : Type} [LinearOrder D] {g : Plane → D}
    (hg : ∀ x y, Killed c n y → Rel c x y → g x = g y) :
    ∃ z, Killed c n z ∧ ∀ x, Killed c n x → g x ≤ g z := by
  obtain ⟨u,_,hu⟩ := Finset.univ.exists_max_image (fun u : Block (ZMod n) => g (divPoint c u))
    Finset.univ_nonempty
  refine ⟨_,divPoint_killed c _ u,fun x hx => ?_⟩
  obtain ⟨t,ht⟩ := hx.rep
  rw [hg _ _ (divPoint_killed c _ t) ht]
  exact hu t (Finset.mem_univ _)

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation ℂ Γ)

theorem Tors.phase_unit (hx : Tors c x) (hy : Tors c y) : v (phase (form c x y)) = 1 := by
  obtain ⟨m,hm,l,hl⟩ := hx
  obtain ⟨n,hn,k,hk⟩ := hy
  apply val_phase v (mul_ne_zero hm hn) (k := alt a l k)
  rw [Nat.cast_mul,mul_assoc,← form_nsmul',← form_nsmul,hl,hk,form_lat]

theorem Rel.val {f : Plane → ℂ} (h : Rel c x y) (hf : Level c n f)
    (hy : Tors c y) : v (f x) = v (f y) := by
  obtain ⟨l,rfl⟩ := h
  rw [hf.period,map_mul,map_pow,map_mul,hy.phase_unit v (tors_lat c l),val_sign]
  simp

#print axioms Killed.max
end CDHDLog.HyperII.Series
