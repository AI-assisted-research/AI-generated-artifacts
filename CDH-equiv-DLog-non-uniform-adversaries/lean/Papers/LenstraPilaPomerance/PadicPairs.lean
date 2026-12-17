import Orbit

/-! HyperII 7.9 and 8.2, ordinary case. For any p-adic embedding
precisely one root in each conjugate pair is a unit. The four-cycle moves
either choice of the two small roots to a prescribed pair. -/
noncomputable section
namespace CDHDLog.HyperII
open IsUltrametricDist

theorem bounded {L : Type} [NormedField L] [IsUltrametricDist L] (x y : L)
    (hs : ‖x+y‖ ≤ 1) (hp : ‖x*y‖ ≤ 1) : ‖x‖ ≤ 1 := by
  by_contra! h
  have hh := norm_add_le_max (x+y) (-y)
  rw [add_neg_cancel_right,norm_neg] at hh
  have ht := (le_max_iff.mp hh).resolve_left (by linarith)
  rw [norm_mul] at hp
  nlinarith

theorem one_small {L : Type} [NormedField L] [IsUltrametricDist L] (x y : L)
    (hs : ‖x+y‖ = 1) (hp : ‖x*y‖ < 1) :
    (‖x‖ < 1 ∧ ‖y‖ = 1) ∨ (‖x‖ = 1 ∧ ‖y‖ < 1) := by
  have hx := bounded x y hs.le hp.le
  have hy := bounded y x (by rw [add_comm]; exact hs.le) (by rw [mul_comm]; exact hp.le)
  have hh := norm_add_le_max x y
  rw [hs] at hh
  rw [norm_mul] at hp
  rcases le_max_iff.mp hh with h|h
  · have he := le_antisymm hx h
    exact .inr ⟨he,by simpa [he] using hp⟩
  · have he := le_antisymm hy h
    exact .inl ⟨by simpa [he] using hp,he⟩

variable {p : ℕ} [Fact p.Prime] {a b : ℤ}

theorem unit_pairs {x y u v : PadicAlgCl p} (h : Quartet p a b x y u v)
    (ho : ¬ (p:ℤ) ∣ b) :
    ((‖x‖ < 1 ∧ ‖y‖ = 1) ∨ (‖x‖ = 1 ∧ ‖y‖ < 1)) ∧
    ((‖u‖ < 1 ∧ ‖v‖ = 1) ∨ (‖u‖ = 1 ∧ ‖v‖ < 1)) := by
  have hp : ‖(p : PadicAlgCl p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)),PadicAlgCl.norm_extends]
    exact Padic.norm_p_lt_one
  have hb : ‖(b : PadicAlgCl p)‖ = 1 := by
    rw [← map_intCast (algebraMap ℚ_[p] (PadicAlgCl p)),PadicAlgCl.norm_extends]
    exact le_antisymm (Padic.norm_int_le_one _) (not_lt.mp (mt Padic.norm_intCast_lt_one_iff.mp ho))
  have hs : ‖(x+y)+(u+v)‖ ≤ 1 := by rw [h.sum]; exact norm_intCast_le_one _ _
  have ht : ‖(x+y)*(u+v)‖ = 1 := by rw [h.prod,hb]
  have hx := bounded _ _ hs ht.le
  have hu := bounded (u+v) (x+y) (by rw [add_comm]; exact hs) (by rw [mul_comm]; exact ht.le)
  rw [norm_mul] at ht
  have h₁ : ‖x+y‖ = 1 := by nlinarith [norm_nonneg (x+y)]
  have h₂ : ‖u+v‖ = 1 := by simpa [h₁] using ht
  exact ⟨one_small x y h₁ (by rw [h.xy]; exact hp),one_small u v h₂ (by rw [h.uv]; exact hp)⟩

#print axioms unit_pairs
end CDHDLog.HyperII
