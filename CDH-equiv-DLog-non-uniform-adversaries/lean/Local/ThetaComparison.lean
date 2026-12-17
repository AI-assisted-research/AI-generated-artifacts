import ThetaEnumeration
import ThetaFaithful
import TorusKernel

/-! Reduction embeds the prime-to-p odd Frobenius kernel in the finite group. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
namespace Normalized
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p : ℕ} [Fact p.Prime] {a b : ℤ} {c : CMRoots p a b}
    (D : Normalized c v)

def source (c : CMRoots p a b) : AddSubgroup (Torus c) where
  carrier := {x | π c x = x}
  zero_mem' := map_zero (π c)
  add_mem' := fun {x y} hx hy => (map_add (π c) x y).trans (congrArg₂ (· + ·) hx hy)
  neg_mem' := fun {x} hx => (map_neg (π c) x).trans (congrArg Neg.neg hx)

theorem source_order (c : CMRoots p a b) (hp : 8100 < p) (hr : regular p a b) :
    (Nat.card (source c) : ℤ) = order p a b := by
  change (Nat.card (Theta.Fix (π c)):ℤ) = _
  rw [(signed c hp).1]
  exact (Lattice.signs_card hp hr (Lattice.charpoly p a b)).1

theorem project_lat (c : CMRoots p a b) (x : Plane) :
    project c x = 0 ↔ ∃ l, x = lat c l := by
  rw [show project c x = 0 ↔ x ∈ lattice c from QuotientAddGroup.eq_zero_iff _,mem]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨block z,by rw [lat_eq,flat_block]⟩
  · rintro ⟨z,rfl⟩
    exact ⟨flat z,(lat_eq c z).symm⟩

def reduce : Torus c →+ D.A :=
  QuotientAddGroup.map (lattice c).toAddSubgroup D.null (AddMonoidHom.id _) (by
    intro x h
    obtain ⟨z,rfl⟩ := (mem c x).mp h
    have hu := D.lat_mem (block z)
    rwa [lat_eq,flat_block] at hu)

theorem reduce_eq (x : Plane) : D.reduce (project c x) = D.πq x := rfl
theorem reduce_commute (x : Torus c) : D.F (D.reduce x) = D.reduce (π c x) := by
  obtain ⟨z,rfl⟩ := onto c x
  rfl

def compareFixed : source c →+ D.fixed :=
  (D.reduce.comp (source c).subtype).codRestrict D.fixed (fun x =>
    (D.reduce_commute x.val).trans (congrArg D.reduce x.property))

theorem compare_inj {m : ℕ} (hm : Nat.card (source c) = m) (ho : Odd m) (hn : ¬ p ∣ m) :
    Function.Injective D.compareFixed := by
  rw [injective_iff_map_eq_zero]
  intro x h
  have he : m • x = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp
    (hm ▸ addOrderOf_dvd_natCard x)
  have he' : m • x.val = 0 := congrArg Subtype.val he
  have hh : D.reduce x.val = 0 := congrArg Subtype.val h
  apply Subtype.ext
  change x.val = 0
  obtain ⟨z,hz⟩ := onto c x.val
  rw [← hz,← map_nsmul,project_lat] at he'
  rw [← hz,D.reduce_eq,D.πq_zero] at hh
  rw [← hz,project_lat]
  obtain ⟨l,hl⟩ := D.faithful hh ho hn he'
  exact ⟨l,by simpa using hl⟩

theorem order_dvd (hp : 8100 < p) (hr : regular p a b)
    {m : ℕ} (he : order p a b = m) (ho : Odd m) (hn : ¬ p ∣ m) :
    m ∣ Nat.card D.fixed := by
  have hm := Int.ofNat_injective ((source_order c hp hr).trans he)
  exact hm ▸ AddSubgroup.card_dvd_of_injective _ (D.compare_inj hm ho hn)

#print axioms order_dvd

end Normalized
end CDHDLog.HyperII.Series
