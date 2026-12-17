import ThetaCharacter

/-! The normalized theta function over the residue field and its Frobenius law. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b} {f : Plane → ℂ}

structure Normalized (c : CMRoots p a b) (v : Valuation ℂ Γ) where
  f : Plane → ℂ
  seed : Seed c v f
  hp : 3 < p

namespace Normalized
variable (D : Normalized c v)

def M := height v c D.f
def th (z : Plane) := lead v (D.M z) (D.f z)
def g (t x : Plane) := chi v c t x * D.th (x+t)

theorem pos (x : Plane) : 0 < D.M x := D.seed.height_pos x
theorem nonzero (x : Plane) : D.M x ≠ 0 := (D.pos x).ne'
theorem le (x : Plane) : v (D.f x) ≤ D.M x := val_le _ _ _ _
theorem on_tors {x : Plane} (h : Tors c x) : D.M x = 1 := D.seed.height_tors D.hp h
theorem law (x y : Plane) : D.M (x+y) * D.M (x-y) = D.M x^2 * D.M y^2 :=
  D.seed.parallelogram D.hp x y

theorem th_ne (x : Plane) : D.th x ≠ 0 ↔ v (D.f x) = D.M x := lead_ne (D.nonzero x)
theorem th_zero_of {x : Plane} (h : D.f x = 0) : D.th x = 0 := by simp [th,h]
@[simp] theorem th_neg (x : Plane) : D.th (-x) = -D.th x := by
  rw [th,th,D.seed.odd,show D.M (-x) = D.M x from D.seed.height_neg _,lead_neg (D.le x)]

@[simp] theorem th_node (t : T2) : D.th (node c t) ≠ 0 ↔ color t = 1 := by
  rw [D.th_ne,D.on_tors (tors_node c _)]
  exact D.seed.support D.hp _

@[simp] theorem th_zero : D.th 0 = 0 := D.th_zero_of
  (by simpa using D.seed.odd_zero (t:=0) color_zero)

theorem th_tors {t : Plane} (ht : Tors c t) (x : Plane) :
    lead v (D.M x) (move c 1 t D.f x) = D.g t x := by
  rw [move,pow_one,g,th]
  have h : v (phase (form c t x)) * D.M (x+t) = D.M x :=
    D.seed.height_translate D.hp x ht
  rw [← h,lead_scale _ (D.le _)]
  rfl

theorem th_period (x : Plane) (l : Lat) :
    D.th (x+lat c l) = chi v c x (lat c l) * sg v a l * D.th x := by
  have he := D.th_tors (tors_lat c l) x
  rw [D.seed.level.act,pow_one,g,← show v (sign a l) * D.M x = D.M x by
      rw [val_sign,one_mul],lead_scale _ (D.le _),chi_swap] at he
  change sg v a l * D.th x = _ at he
  rw [mul_assoc,he,mul_inv_cancel_left₀ (chi_ne _ _ _ _)]

theorem some_shift (x : Plane) : ∃ t, D.th (x+node c t) ≠ 0 := by
  obtain ⟨t,ht⟩ := height_eq v c D.f x
  rw [sizeAt_eq] at ht
  refine ⟨t,(D.th_ne _).mpr ?_⟩
  apply mul_left_cancel₀ (weight_pos v c (node c t) x).ne'
  exact ht.symm.trans (D.seed.height_translate D.hp x (tors_node c t)).symm

theorem th_f : ∃ u : Res v, u ≠ 0 ∧ ∀ x, D.th (frob c x) = u * D.th x ^ p := by
  obtain ⟨u,hu,h⟩ := D.seed.close_all D.hp
  have hn : ac v u ≠ 0 := (map_ne_zero _).mpr (v.ne_zero_iff.mp (by rw [hu]; exact one_ne_zero))
  refine ⟨(ac v u)⁻¹,inv_ne_zero hn,fun x => ?_⟩
  have he := (lead_close (D.nonzero (frob c x))
    (show v (D.f x ^ p) ≤ D.M (frob c x) from by
      rw [map_pow]; exact D.seed.global_upper D.hp x)
    (show v (u * D.f (frob c x)) ≤ D.M (frob c x) by
      rw [map_mul,hu,one_mul]; exact D.le _)).mpr (h x)
  have he' : lead v (D.M (frob c x)) (u*D.f (frob c x)) = ac v u * D.th (frob c x) := by
    simpa only [hu,one_mul,th] using lead_scale u (D.le (frob c x))
  rw [he',show D.M (frob c x) = D.M x ^ p from D.seed.height_f D.hp x,
    lead_pow (D.le _)] at he
  apply mul_left_cancel₀ hn
  rw [mul_inv_cancel_left₀ hn]
  exact he.symm

include D in
theorem charP : CharP (Res v) p := char_res v D.seed.ord.small
include D in
theorem two_ne : (2:Res v) ≠ 0 := by
  let : CharP (Res v) p := D.charP
  exact odd_two_ne D.seed.ord.hp _

#print axioms th_f
end Normalized
end CDHDLog.HyperII.Series
