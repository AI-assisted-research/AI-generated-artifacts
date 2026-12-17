import WeilQuartic

/-! HyperII §§7–8. The two independent sign tests needed below are
nontrivial on the absolute Galois group. They admit a simultaneous
negative value even when their quadratic fields coincide. -/
noncomputable section
namespace CDHDLog.HyperII
open Polynomial
variable {K : Type} [Field K]
    {p : ℕ} {a b : ℤ} {x y u v : K}

structure Quartet (p : ℕ) (a b : ℤ) (x y u v : K) : Prop where
  xy : x*y = p
  uv : u*v = p
  sum : (x+y)+(u+v) = a
  prod : (x+y)*(u+v) = b

theorem Quartet.disc (h : Quartet p a b x y u v) :
    ((x+y)-(u+v))^2 = ((a^2-4*b : ℤ) : K) := by
  push_cast
  rw [← h.sum,← h.prod]
  ring

theorem Quartet.cross (h : Quartet p a b x y u v) :
    ((x-y)*(u-v))^2 = (((b+4*(p:ℤ))^2-4*(p:ℤ)*a^2 : ℤ) : K) := by
  push_cast
  rw [← h.sum,← h.prod,mul_pow,show (x-y)^2=(x+y)^2-4*p by linear_combination -4*h.xy,
    show (u-v)^2=(u+v)^2-4*p by linear_combination -4*h.uv]
  ring

variable [CharZero K]

theorem opposite_sign [IsGalois ℚ K] {d : ℤ} (hd : ¬ IsSquare d) (hx : x^2 = (d:K)) :
    ∃ σ : Gal(K/ℚ), σ x = -x := by
  by_contra! h
  have hall (σ : Gal(K/ℚ)) : σ x = x := by
    have he : (σ x)^2 = x^2 := by rw [← map_pow,hx,map_intCast]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_right (h σ)
  obtain ⟨r,rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr hall
  apply hd
  rw [← Rat.isSquare_intCast_iff,isSquare_iff_exists_sq]
  exact ⟨r,(algebraMap ℚ K).injective (by rw [map_intCast,map_pow,hx])⟩

theorem both_signs [IsGalois ℚ K] {d e : ℤ} (hd : ¬ IsSquare d) (he : ¬ IsSquare e)
    (hx : x^2 = (d:K)) (hy : y^2 = (e:K)) :
    ∃ σ : Gal(K/ℚ), σ x = -x ∧ σ y = -y := by
  obtain ⟨σ,hσ⟩ := opposite_sign hd hx
  obtain ⟨τ,hτ⟩ := opposite_sign he hy
  have h₁ : (σ y)^2 = y^2 := by rw [← map_pow,hy,map_intCast]
  have h₂ : (τ x)^2 = x^2 := by rw [← map_pow,hx,map_intCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h₁ with h₁|h₁
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h₂ with h₂|h₂
    · exact ⟨τ.trans σ,by simp [h₂,hσ],by simp [hτ,h₁]⟩
    · exact ⟨τ,h₂,hτ⟩
  · exact ⟨σ,hσ,h₁⟩

#print axioms both_signs
end CDHDLog.HyperII
