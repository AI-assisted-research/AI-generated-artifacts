import WittTwist

/-! Choose a valuation ring of the algebraic closure of Frac W
dominating the actual Witt ring. Its multiplicative valuation on W sends
p to a value strictly less than 1 and every Witt unit to 1. -/
noncomputable section
namespace CDHDLog.HyperII.Witt
variable {p : ℕ} [Fact p.Prime] {a b : ℤ}

def inclusion (p : ℕ) [Fact p.Prime] : W p →+* E p :=
  (algebraMap (K p) (E p)).comp (algebraMap (W p) (K p))

theorem inclusion_inj (p : ℕ) [Fact p.Prime] : Function.Injective (inclusion p) :=
  (algebraMap (K p) (E p)).injective.comp (IsFractionRing.injective _ _)

structure Extension (p : ℕ) [Fact p.Prime] where
  ring : ValuationSubring (E p)
  le : ∀ x, inclusion p x ∈ ring.toSubring
  dominates : IsLocalHom ((inclusion p).codRestrict ring.toSubring le)

theorem extension (p : ℕ) [Fact p.Prime] : Nonempty (Extension p) := by
  obtain ⟨A,h,he⟩ := IsLocalRing.exists_factor_valuationRing (inclusion p)
  exact ⟨⟨A,h,he⟩⟩

namespace Extension
variable (A : Extension p)

abbrev v := A.ring.valuation

theorem unit (x : W p) : A.v (inclusion p x) = 1 ↔ IsUnit x := by
  let f := (inclusion p).codRestrict A.ring.toSubring A.le
  let : IsLocalHom f := A.dominates
  change A.ring.valuation ↑(f x) = 1 ↔ IsUnit x
  rw [← A.ring.valuation_eq_one_iff (f x)]
  exact ⟨IsUnit.of_map f _,fun h => h.map f⟩

theorem small : A.v p < 1 := by
  rw [← map_natCast (inclusion p)]
  refine lt_of_le_of_ne ((A.ring.valuation_le_one_iff _).mpr (A.le _)) ?_
  exact mt (A.unit _).mp (WittVector.irreducible p).not_isUnit

theorem on_integer (h : ¬ (p:ℤ) ∣ b) : A.v b = 1 := by
  rw [← map_intCast (inclusion p),A.unit]
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  change (WittVector.constantCoeff : W p →+* Residue p) (b : W p) ≠ 0
  rw [map_intCast,Ne,CharP.intCast_eq_zero_iff _ p]
  exact h

theorem on_witt (x : W p) (hx : x ≠ 0) :
    ∃ n : ℕ, A.v (inclusion p x) = A.v p ^ n ∧ x ∈ Ideal.span {(p : W p)^n} := by
  obtain ⟨m,u,rfl⟩ := WittVector.exists_eq_pow_p_mul' x hx
  refine ⟨m,?_,Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)⟩
  rw [map_mul,map_pow,map_natCast,map_mul,map_pow,(A.unit _).mpr u.isUnit,mul_one]

theorem bounded {L : Type} [Field L] (U : ValuationSubring L) {x : L} (h : IsIntegral ℤ x) : U.valuation x ≤ 1 := by
  obtain ⟨y,rfl⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp
    (h.tower_top (A:=U))
  exact (U.valuation_le_one_iff _).mpr y.property

theorem pair (x y : E p) (hx : A.v x ≤ 1) (hy : A.v y ≤ 1)
    (hs : A.v (x+y) = 1) (hp : A.v (x*y) < 1) :
    (A.v x < 1 ∧ A.v y = 1) ∨ (A.v x = 1 ∧ A.v y < 1) := by
  have hh := A.v.map_add x y
  rw [hs] at hh
  rw [map_mul] at hp
  rcases le_max_iff.mp hh with h|h
  · have he := le_antisymm hx h
    exact .inr ⟨he,by simpa [he] using hp⟩
  · have he := le_antisymm hy h
    exact .inl ⟨by simpa [he] using hp,he⟩

theorem pairs {x y u v : E p} (H : Quartet p a b x y u v)
    (ho : ¬ (p:ℤ) ∣ b) :
    ((A.v x < 1 ∧ A.v y = 1) ∨ (A.v x = 1 ∧ A.v y < 1)) ∧
    ((A.v u < 1 ∧ A.v v = 1) ∨ (A.v u = 1 ∧ A.v v < 1)) := by
  have hx := bounded A.ring H.integral
  have hy := bounded A.ring (show Quartet p a b y x u v from
    ⟨by rw [mul_comm,H.xy],H.uv,by rw [add_comm y,H.sum],by rw [add_comm y,H.prod]⟩).integral
  have H' : Quartet p a b u v x y :=
    ⟨H.uv,H.xy,by rw [add_comm,H.sum],by rw [mul_comm,H.prod]⟩
  have hu := bounded A.ring H'.integral
  have hv := bounded A.ring (show Quartet p a b v u x y from
    ⟨by rw [mul_comm,H'.xy],H'.uv,by rw [add_comm v,H'.sum],by rw [add_comm v,H'.prod]⟩).integral
  have hxy := (A.v.map_add _ _).trans (max_le hx hy)
  have huv := (A.v.map_add _ _).trans (max_le hu hv)
  have hh : A.v (x+y)*A.v (u+v) = 1 := by rw [← map_mul,H.prod,A.on_integer ho]
  have hs : A.v (x+y) = 1 := hxy.antisymm (hh.ge.trans (mul_le_of_le_one_right zero_le huv))
  have ht : A.v (u+v) = 1 := by rw [hs,one_mul] at hh; exact hh
  exact ⟨A.pair _ _ hx hy hs (by rw [H.xy]; exact A.small),
    A.pair _ _ hu hv ht (by rw [H.uv]; exact A.small)⟩

#print axioms pairs
end Extension
end CDHDLog.HyperII.Witt
