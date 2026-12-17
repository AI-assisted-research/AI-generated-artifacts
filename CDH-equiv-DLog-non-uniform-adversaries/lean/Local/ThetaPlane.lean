import TorusMaps

/-! Pair coordinates for the CM periods. The real trace basis is (1,t).
Its alternating form is unimodular even when the real quadratic order is
not maximal. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped ComplexConjugate

abbrev Pair (R : Type) := R × R
abbrev Z := Pair ℤ
abbrev R2 := Pair ℝ
abbrev Block (R : Type) := Pair (Pair R)
abbrev Lat := Block ℤ

def pair {R : Type} [CommRing R] (a : R) (u v : Pair R) :=
  u.1*v.2 + u.2*v.1 + a*u.2*v.2

def tr {R : Type} [CommRing R] (a b : R) (u : Pair R) : Pair R :=
  (-b*u.2,u.1+a*u.2)

def alt {R : Type} [CommRing R] (a : R) (x y : Block R) :=
  pair a x.2 y.1 - pair a x.1 y.2

def forward {R : Type} [CommRing R] (l a b : R) (x : Block R) : Block R :=
  (-(l • x.2),x.1 + tr a b x.2)

def dual {R : Type} [CommRing R] (l a b : R) (x : Block R) : Block R :=
  (tr a b x.1 + l • x.2, -x.1)

def flat {R : Type} (z : Block R) : Fin 4 → R := ![z.1.1,z.1.2,z.2.1,z.2.2]

def block {R : Type} (v : Fin 4 → R) : Block R := ((v 0,v 1),(v 2,v 3))

@[simp] theorem flat_block {R : Type} (v : Fin 4 → R) : flat (block v) = v := by
  funext i; fin_cases i <;> rfl
@[simp] theorem block_flat {R : Type} (z : Block R) : block (flat z) = z := rfl

section
variable {R : Type} [CommRing R] (a b : R)

theorem pair_swap (u v : Pair R) : pair a u v = pair a v u := by unfold pair; ring
@[simp] theorem pair_add (u v w : Pair R) :
    pair a (u+v) w = pair a u w + pair a v w := by simp [pair]; ring
@[simp] theorem pair_add' (u v w : Pair R) :
    pair a u (v+w) = pair a u v + pair a u w := by simp [pair]; ring
@[simp] theorem pair_zero (u : Pair R) : pair a 0 u = 0 := by simp [pair]
@[simp] theorem pair_zero' (u : Pair R) : pair a u 0 = 0 := by simp [pair]
theorem pair_tr (u v : Pair R) : pair a (tr a b u) v = pair a u (tr a b v) := by
  simp [tr,pair]; ring
theorem pair_tr_diag (u : Pair R) : pair a u (tr a b u) =
    u.1^2+2*a*u.1*u.2+(a^2-b)*u.2^2 := by simp [pair,tr]; ring
end

def castZ : Z →+ R2 where
  toFun n := (n.1,n.2)
  map_zero' := by simp
  map_add' _ _ := by simp

def castL : Lat →+ Block ℝ where
  toFun z := (castZ z.1,castZ z.2)
  map_zero' := by simp
  map_add' _ _ := by simp

@[simp] theorem cast_pair (a : ℤ) (x y : Z) :
    pair (a:ℝ) (castZ x) (castZ y) = (pair a x y : ℤ) := by simp [pair,castZ]
@[simp] theorem cast_alt (a : ℤ) (x y : Lat) :
    alt (a:ℝ) (castL x) (castL y) = (alt a x y : ℤ) := by simp [alt,castL]
@[simp] theorem cast_tr (a b : ℤ) (x : Z) :
    tr (a:ℝ) (b:ℝ) (castZ x) = castZ (tr a b x) := by simp [tr,castZ]

theorem flat_F (p : ℕ) (a b : ℤ) (z : Lat) :
    flat (forward (p:ℤ) a b z) = (Lattice.F p a b).mulVec (flat z) := by
  funext i
  fin_cases i <;> simp [flat,forward,tr,Lattice.F,Matrix.mulVec,dotProduct,
    Fin.sum_univ_succ]

theorem flat_V (p : ℕ) (a b : ℤ) (z : Lat) :
    flat (dual (p:ℤ) a b z) = (Lattice.V p a b).mulVec (flat z) := by
  funext i
  fin_cases i <;> simp [flat,dual,tr,Lattice.V,Matrix.mulVec,dotProduct,
    Fin.sum_univ_succ]
  ring

variable {p : ℕ} [Fact p.Prime] {a b : ℤ} (c : CMRoots p a b)

def left := 2*(c.x:ℂ).re
def right := 2*(c.u:ℂ).re

def ev (t : ℝ) (u : R2) := u.1 + t*u.2

def hor : R2 →ₗ[ℝ] Plane where
  toFun u := ((ev (left c) u : ℂ),(ev (right c) u : ℂ))
  map_add' _ _ := by simp [ev]; constructor <;> ring
  map_smul' _ _ := by simp [ev,Complex.real_smul]; constructor <;> ring

def loc : Block ℝ →ₗ[ℝ] Plane where
  toFun z := hor c z.1 + frob c (hor c z.2)
  map_add' _ _ := by simp; abel
  map_smul' _ _ := by simp [smul_add]

theorem loc_eq (z : Block ℝ) : loc c z = transform c (flat z) := by
  apply Prod.ext <;> simp [loc,hor,frob,transform,component,flat,left,right,ev]

theorem loc_bijective : Function.Bijective (loc c) := by
  have he : ⇑(loc c) = (transform c) ∘ flat := funext (loc_eq c)
  rw [he]
  exact (bijective c).comp ⟨(Function.LeftInverse.injective block_flat),
    (Function.RightInverse.surjective flat_block)⟩

def lat := (loc c).toAddMonoidHom.comp castL

theorem lat_eq (z : Lat) : lat c z = point c (flat z) := by
  change loc c (castL z) = _
  rw [loc_eq]
  unfold point
  change transform c _ = transform c _
  congr 1
  funext i; fin_cases i <;> rfl

theorem lat_f (z : Lat) : frob c (lat c z) = lat c (forward (p:ℤ) a b z) := by
  rw [lat_eq,lat_eq,(on_periods c _).1,flat_F]

theorem lat_v (z : Lat) : versch c (lat c z) = lat c (dual (p:ℤ) a b z) := by
  rw [lat_eq,lat_eq,(on_periods c _).2,flat_V]

def form (z w : Plane) := (hermitian c z w).im

theorem form_loc (z w : Block ℝ) : form c (loc c z) (loc c w) = alt (a:ℝ) z w := by
  rw [form,loc_eq,loc_eq,imaginary]
  simp [alt,pair,flat]; ring

theorem form_lat (z w : Lat) : form c (lat c z) (lat c w) = (alt a z w : ℤ) := by
  exact (form_loc c (castL z) (castL w)).trans (cast_alt a z w)

#print axioms form_lat
end CDHDLog.HyperII.Series
