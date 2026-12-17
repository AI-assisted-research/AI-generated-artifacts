import ThetaHalf
import ThetaSplit

/-! Division points on the complex torus, represented on the covering space. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

variable {p : ℕ} [Fact p.Prime] {a b : ℤ} (c : CMRoots p a b)

def Killed (n : ℕ) (x : Plane) := ∃ l, n • x = lat c l
def Tors (x : Plane) := ∃ n : ℕ, n ≠ 0 ∧ Killed c n x
def tors := {x | Tors c x}

theorem tors_lat (l : Lat) : Tors c (lat c l) := ⟨1,one_ne_zero,l,one_smul _ _⟩
theorem killed_node (u : T2) : Killed c 2 (node c u) := ⟨_,double_mid c (lift2 u)⟩
theorem tors_node (u : T2) : Tors c (node c u) := ⟨2,by decide,killed_node c u⟩
theorem tors_mid (l : Lat) : Tors c (mid c l) := ⟨2,by decide,_,double_mid c l⟩
theorem tors_V (k : Z) : Tors c (stepV c k) :=
  ⟨p,(Fact.out : p.Prime).ne_zero,_,stepV_period c k⟩
theorem tors_F (k : Z) : Tors c (stepF c k) :=
  ⟨p,(Fact.out : p.Prime).ne_zero,_,stepF_period c k⟩

variable {c} {x y : Plane} {n : ℕ}

theorem Killed.add (hx : Killed c n x) (hy : Killed c n y) : Killed c n (x+y) := by
  obtain ⟨l,hl⟩ := hx
  obtain ⟨m,hm⟩ := hy
  exact ⟨l+m,by rw [smul_add,hl,hm,map_add]⟩

theorem Killed.neg (hx : Killed c n x) : Killed c n (-x) := by
  obtain ⟨l,hl⟩ := hx
  exact ⟨-l,by rw [smul_neg,hl,map_neg]⟩

theorem Killed.mul (hx : Killed c n x) (k : ℕ) : Killed c (k*n) x := by
  obtain ⟨l,hl⟩ := hx
  exact ⟨k • l,by rw [mul_smul,hl,map_nsmul]⟩

theorem Killed.tors (hx : Killed c n x) (hn : n ≠ 0) : Tors c x := ⟨n,hn,hx⟩

theorem Tors.add (hx : Tors c x) (hy : Tors c y) : Tors c (x+y) := by
  obtain ⟨m,hm,hx⟩ := hx
  obtain ⟨n,hn,hy⟩ := hy
  exact ((hx.mul n).add (by rw [mul_comm]; exact hy.mul m)).tors (mul_ne_zero hn hm)

theorem Tors.neg (hx : Tors c x) : Tors c (-x) := by
  obtain ⟨n,hn,hx⟩ := hx
  exact hx.neg.tors hn

theorem Tors.sub (hx : Tors c x) (hy : Tors c y) : Tors c (x-y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

theorem Tors.of_mul (hn : n ≠ 0) (hx : Tors c (n • x)) : Tors c x := by
  obtain ⟨m,hm,l,hl⟩ := hx
  exact ⟨m*n,mul_ne_zero hm hn,l,by rw [mul_smul,hl]⟩

theorem Tors.nsmul (hx : Tors c x) (k : ℕ) : Tors c (k • x) := by
  obtain ⟨n,hn,l,hl⟩ := hx
  exact ⟨n,hn,k • l,by rw [smul_comm,hl,map_nsmul]⟩

theorem Tors.half (hx : Tors c x) : Tors c (Series.half x) :=
  Tors.of_mul (n:=2) (by decide) (by rwa [double_half])

theorem Tors.f (hx : Tors c x) : Tors c (frob c x) := by
  obtain ⟨n,hn,l,hl⟩ := hx
  exact ⟨n,hn,forward (p:ℤ) a b l,by rw [← map_nsmul,hl,lat_f]⟩

theorem Tors.v (hx : Tors c x) : Tors c (versch c x) := by
  obtain ⟨n,hn,l,hl⟩ := hx
  exact ⟨n,hn,dual (p:ℤ) a b l,by rw [← map_nsmul,hl,lat_v]⟩

def divide (n : ℕ) (x : Plane) := (n:ℝ)⁻¹ • x

theorem mul_divide (hn : n ≠ 0) (x : Plane) : n • divide n x = x := by
  rw [divide,← Nat.cast_smul_eq_nsmul ℝ,smul_inv_smul₀ (Nat.cast_ne_zero.mpr hn)]

theorem divide_mul (hn : n ≠ 0) (x : Plane) : divide n (n • x) = x := by
  rw [divide,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn)]

theorem Tors.divide (hx : Tors c x) (hn : n ≠ 0) : Tors c (Series.divide n x) :=
  Tors.of_mul hn (by rwa [mul_divide hn])

theorem cancel_nsmul (hn : n ≠ 0) (h : n • x = n • y) : x = y := by
  rw [← divide_mul hn x,← divide_mul hn y,h]

#print axioms Tors.add
end CDHDLog.HyperII.Series
