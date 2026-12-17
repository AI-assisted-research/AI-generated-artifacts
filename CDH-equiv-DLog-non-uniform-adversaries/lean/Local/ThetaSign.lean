import ThetaPhase

/-! The odd quadratic refinement fixed by the two integral operators.
The same sign applies to F and V. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period

def d {R : Type} [Zero R] [One R] : Pair R := (0,1)

def refinement {R : Type} [CommRing R] (a : R) (z : Block R) :=
  pair a z.1 z.2 + pair a d (z.1+z.2)

def sign (a : ℤ) (z : Lat) := phase (refinement a z : ℤ)

abbrev T2 := Block (ZMod 2)
def parity : Lat →+ T2 where
  toFun z := ((z.1.1,z.1.2),(z.2.1,z.2.2))
  map_zero' := by simp
  map_add' _ _ := by simp

def lift2 (z : T2) : Lat := ((z.1.1.val,z.1.2.val),(z.2.1.val,z.2.2.val))

@[simp] theorem parity_lift (z : T2) : parity (lift2 z) = z := by simp [parity,lift2]
@[simp] theorem lift2_zero : lift2 0 = 0 := by simp [lift2]

theorem parity_zero {z : Lat} : parity z = 0 ↔ ∃ w : Lat, z = 2 • w := by
  constructor
  · intro h
    simp [parity,CharP.intCast_eq_zero_iff] at h
    obtain ⟨⟨⟨i,hi⟩,⟨j,hj⟩⟩,⟨⟨k,hk⟩,⟨l,hl⟩⟩⟩ := h
    exact ⟨((i,j),(k,l)),by ext <;> simp [hi,hj,hk,hl]⟩
  · rintro ⟨w,rfl⟩
    ext <;> simp [parity,two_smul,CharTwo.add_self_eq_zero]

theorem same_parity {z w : Lat} : parity z = parity w ↔ ∃ u : Lat, z = w + 2 • u := by
  rw [← sub_eq_zero,← map_sub,parity_zero]
  exact exists_congr fun _ => by rw [sub_eq_iff_eq_add',eq_comm]

variable {p : ℕ} {a b : ℤ}

theorem alt_parity (a : ℤ) (z w : Lat) :
    ((alt a z w : ℤ) : ZMod 2) = alt (a:ZMod 2) (parity z) (parity w) := by
  simp [parity,alt,pair]

theorem refinement_parity (a : ℤ) (z : Lat) :
    ((refinement a z : ℤ) : ZMod 2) = refinement (a:ZMod 2) (parity z) := by
  simp [parity,refinement,pair,d]

theorem parity_f (hp : Odd p) (ha : Odd a) (hb : Odd b) (z : Lat) :
    parity (forward (p:ℤ) a b z) = forward 1 1 1 (parity z) := by
  simp [parity,forward,tr,hp.natCast_zmod_two,ha.intCast_zmod_two,hb.intCast_zmod_two]

theorem parity_v (hp : Odd p) (ha : Odd a) (hb : Odd b) (z : Lat) :
    parity (dual (p:ℤ) a b z) = dual 1 1 1 (parity z) := by
  simp [parity,dual,tr,hp.natCast_zmod_two,ha.intCast_zmod_two,hb.intCast_zmod_two]

theorem sign_f (hp : Odd p) (ha : Odd a) (hb : Odd b) (z : Lat) :
    sign a (forward (p:ℤ) a b z) = sign a z := by
  apply phase_int_congr
  rw [refinement_parity,refinement_parity,ha.intCast_zmod_two,parity_f hp ha hb]
  exact (by decide : ∀ t : T2, refinement 1 (forward 1 1 1 t) = refinement 1 t) _

theorem sign_v (hp : Odd p) (ha : Odd a) (hb : Odd b) (z : Lat) :
    sign a (dual (p:ℤ) a b z) = sign a z := by
  apply phase_int_congr
  rw [refinement_parity,refinement_parity,ha.intCast_zmod_two,parity_v hp ha hb]
  exact (by decide : ∀ t : T2, refinement 1 (dual 1 1 1 t) = refinement 1 t) _

theorem sign_congr {z w : Lat} (h : parity z = parity w) : sign a z = sign a w := by
  apply phase_int_congr
  rw [refinement_parity,refinement_parity,h]

@[simp] theorem sign_zero (a : ℤ) : sign a 0 = 1 := by simp [sign,refinement]
@[simp] theorem sign_neg (a : ℤ) (z : Lat) : sign a (-z) = sign a z := by
  apply sign_congr
  ext <;> simp [parity,CharTwo.neg_eq]

@[simp] theorem sign_sq (a : ℤ) (z : Lat) : sign a z ^ 2 = 1 := phase_int_sq (refinement a z)
@[simp] theorem sign_ne (a : ℤ) (z : Lat) : sign a z ≠ 0 := phase_ne _

theorem sign_odd_pow (hp : Odd p) (a : ℤ) (z : Lat) : sign a z ^ p = sign a z := by
  obtain ⟨k,hk⟩ := hp
  rw [hk,pow_succ,pow_mul,sign_sq,one_pow,one_mul]

theorem sign_double (a : ℤ) (z : Lat) : sign a (2 • z) = 1 := by
  rw [← sign_zero a]
  exact sign_congr ((parity_zero.mpr ⟨z,rfl⟩).trans (map_zero parity).symm)

theorem sign_add (a : ℤ) (z w : Lat) :
    sign a (z+w) = sign a z * sign a w * phase (alt a z w : ℤ) := by
  rw [sign,sign,sign,← phase_add,← phase_add,← Int.cast_add,← Int.cast_add]
  apply phase_int_congr
  simp only [refinement,pair,d,Prod.fst_add,Prod.snd_add,alt]
  push_cast
  simp only [CharTwo.sub_eq_add]
  ring

#print axioms sign_f
end CDHDLog.HyperII.Series
