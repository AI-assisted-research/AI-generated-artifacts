import ThetaChart

/-! Descent of geometric points with either sign of Frobenius. -/
noncomputable section
namespace CDHDLog.HyperII.Theta
open Polynomial PointCount
variable {K L : Type} [Field K] [Field L] [Fintype K]

theorem fixed_option (i : K →+* L) (x : Option L) :
    x.map (· ^ Fintype.card K) = x ↔ ∃ z : Option K, z.map i = x := by
  cases x with
  | none => exact ⟨fun _ => ⟨none,rfl⟩,fun _ => rfl⟩
  | some x =>
    simp only [Option.map_some,Option.some.injEq,fixed_field i]
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨some z,rfl⟩
    · rintro ⟨(_|z),h⟩
      · contradiction
      exact ⟨z,Option.some.inj h⟩

theorem fixed_scaled (i : K →+* L) {d e : L} (hd : d ≠ 0) (he : e*d^Fintype.card K=d)
    (y : L) : e*y^Fintype.card K=y ↔ ∃ z, d*i z = y := by
  constructor
  · intro h
    have hh : (y/d)^Fintype.card K = y/d := by
      rw [div_pow,div_eq_div_iff (pow_ne_zero _ hd) hd]
      calc
        _ = y^Fintype.card K * (e*d^Fintype.card K) := by rw [he]
        _ = _ := by rw [← mul_assoc,mul_comm _ e,h]
    obtain ⟨z,hz⟩ := (fixed_field i _).mp hh
    exact ⟨z,by rw [hz,mul_div_cancel₀ _ hd]⟩
  · rintro ⟨z,rfl⟩
    rw [mul_pow,← mul_assoc,he,(fixed_field i _).mpr ⟨z,rfl⟩]

def descend {f : K[X]} {g : L[X]} (i : K →+* L) (hf : f.map i = g)
    {c : K} {d e : L} (hd : d ≠ 0) (hc : d^2 = i c) (he : e*d^Fintype.card K=d)
    (s : Chart g → Chart g)
    (hs : ∀ z, (s z).val = (z.val.1.map (· ^ Fintype.card K),e*z.val.2^Fintype.card K)) :
    Chart f c ≃ Fix s := by
  have hn : c ≠ 0 := by intro h; rw [h,map_zero] at hc; exact pow_ne_zero 2 hd hc
  have hxy (x : Option K) (y : K) :
      (d * i y)^2 = sectionValue g (x.map i) / 1 ↔ y^2 = sectionValue f x / c := by
    rw [← hf,section_map,div_one,mul_pow,hc,← _root_.map_pow,← _root_.map_mul,
      i.injective.eq_iff,mul_comm c,eq_div_iff hn]
  have hfix (z : Chart g) : s z = z ↔
      (∃ x : Option K, x.map i = z.val.1) ∧ (∃ y, d*i y = z.val.2) := by
    rw [Subtype.ext_iff,hs,Prod.mk.injEq,fixed_option i,fixed_scaled i hd he]
  let build : Chart f c → Fix s := fun z =>
    ⟨⟨(z.val.1.map i,d*i z.val.2),(hxy ..).mpr z.property⟩,
      (hfix _).mpr ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩⟩
  refine Equiv.ofBijective build ⟨?_,?_⟩
  · intro z w h
    have heq : (z.val.1.map i,d*i z.val.2) = (w.val.1.map i,d*i w.val.2) :=
      congrArg (fun z : Fix s => z.val.val) h
    exact Subtype.ext (Prod.ext (Option.map_injective i.injective (Prod.mk.inj heq).1)
      (i.injective (mul_left_cancel₀ hd (Prod.mk.inj heq).2)))
  · intro z
    obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := (hfix z.val).mp z.property
    exact ⟨⟨(x,y),(hxy x y).mp (by rw [hx,hy]; exact z.val.property)⟩,
      Subtype.ext (Subtype.ext (Prod.ext hx hy))⟩

#print axioms descend
end CDHDLog.HyperII.Theta
