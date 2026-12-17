import Oracle

/-! Check the group quantifier of Theorem 1 against ordinary finite
cyclic groups. In both directions each public generator has exactly
the required parametrization by powers. -/
noncomputable section
namespace CDHDLog
namespace Presentation
variable {p : ℕ}

theorem order (P : Presentation p) : Nat.card P.G = p :=
  (Nat.card_congr P.label).symm.trans (Nat.card_zmod p)

theorem cyclic (P : Presentation p) (x : P.G) : let := P.group; x ∈ Subgroup.zpowers P.g := by
  let := P.group
  obtain ⟨a,rfl⟩ := P.label.surjective x
  rw [P.power]
  exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _

variable {G : Type} [Group G] [Finite G] (g : G) (hp : p.Prime)
    (hG : Nat.card G = p) (hg : ∀ x : G, x ∈ Subgroup.zpowers g)
include hp hG hg in
theorem powers_bijective : Function.Bijective (fun a : ZMod p => g ^ a.val) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  apply (Nat.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,(Nat.card_zmod p).trans hG.symm⟩
  intro a b hab
  have he : a.val ≡ b.val [MOD p] := by
    have he : a.val ≡ b.val [MOD orderOf g] := pow_eq_pow_iff_modEq.mp hab
    rwa [orderOf_eq_card_of_forall_mem_zpowers hg,hG] at he
  simpa only [ZMod.natCast_zmod_val] using
    (ZMod.natCast_eq_natCast_iff a.val b.val p).mpr he

def ofCyclic (g : G) (hp : p.Prime) (hG : Nat.card G = p)
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g) : Presentation p where
  G := G
  g := g
  label := Equiv.ofBijective _ (powers_bijective g hp hG hg)
  power _ := rfl
end Presentation

theorem Forward.on_cyclic (h : Forward) :
    ∃ (code : Machine.Program) (time : Polynomial ℕ) (C : ℕ),
      ∀ p : ℕ, ∀ hp : p.Prime, ∃ σ : List Bool, σ.length ≤ 4*ell p ∧
        ∀ (G : Type) [Group G] [Finite G] (g : G) (hG : Nat.card G = p)
          (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (a : ZMod p),
          Machine.solvesLog (Presentation.ofCyclic g hp hG hg) code a σ
            (time.eval (ell p)) (C*ell p^4) := by
  obtain ⟨code,time,C,he⟩ := h
  refine ⟨code,time,C,?_⟩
  intro p hp
  obtain ⟨σ,hs,hh⟩ := he p hp
  exact ⟨σ,hs,fun G _ _ g hG hg a => hh _ a⟩

#print axioms Forward.on_cyclic
end CDHDLog
