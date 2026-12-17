import IdealClass

/-! Conjugate ideals, multiplicativity of their norm and a containment
criterion for equality using a nonzero principal norm. -/
noncomputable section
namespace CDHDLog.Divisor
variable {p : ℕ} [Fact p.Prime] {f : Pol p}

def bar (I : Ideal (Coord f)) := I.map (starRingEnd (Coord f))
def sizeId (I : Ideal (Coord f)) := I * bar I

theorem bar_line (x : Coord f) : bar (line x) = line (star x) := by
  rw [bar,line,Ideal.map_span,Set.image_singleton]
  rfl

theorem bar_pair (f u v : Pol p) : bar (pairId f u v) = pairId f u (-v) := by
  have he : starRingEnd (Coord f) (embed f u) = embed f u := by
    change star (embed f u) = _
    apply QuadraticAlgebra.ext <;> simp
  have hw : starRingEnd (Coord f) (Yminus f v) = -Yminus f (-v) := by
    change star (Yminus f v) = _
    apply QuadraticAlgebra.ext <;> simp [Yminus]
  rw [bar,pairId,pairId,Ideal.map_span,Set.image_insert_eq,Set.image_singleton,he,hw]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro x hx
    rcases (Set.mem_insert_iff.mp hx) with rfl|hx
    · exact first _ _ _
    · rw [Set.mem_singleton_iff] at hx
      rw [hx]; exact neg_mem (second _ _ _)
  · apply Ideal.span_le.mpr
    intro x hx
    rcases (Set.mem_insert_iff.mp hx) with rfl|hx
    · exact Ideal.subset_span (by simp)
    · rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact (neg_mem_iff.mp (Ideal.subset_span (by simp)))

@[simp] theorem size_line (x : Coord f) :
    sizeId (line x) = line (embed f (QuadraticAlgebra.norm x)) := by
  rw [sizeId,bar_line,← line_mul,QuadraticAlgebra.algebraMap_norm_eq_mul_star]

theorem size_real (u : Pol p) :
    sizeId (line (embed f u)) = line (embed f u) * line (embed f u) := by
  have he : star (embed f u) = embed f u := by apply QuadraticAlgebra.ext <;> simp
  rw [sizeId,bar_line,he]

theorem size_pair (hp : 2 < p) (hs : Squarefree f) {u v : Pol p} (hd : u ∣ f-v^2) :
    sizeId (pairId f u v) = line (embed f u) := by
  rw [sizeId,bar_pair,norm_id hp hs hd]

theorem size_mul (I J : Ideal (Coord f)) :
    sizeId (I*J) = sizeId I * sizeId J := by
  unfold sizeId bar
  rw [Ideal.map_mul]
  ac_rfl

theorem eq_of_size [IsDomain (Coord f)] {I J : Ideal (Coord f)} {x : Coord f}
    (hx : x ≠ 0) (hle : I ≤ J) (hi : sizeId I = line x) (hj : sizeId J = line x) :
    I = J := by
  have hbar : bar I ≤ bar J := Ideal.map_mono hle
  have h₁ : line x ≤ I * bar J := hi ▸ Ideal.mul_mono_right hbar
  have h₂ : I * bar J = line x :=
    le_antisymm ((Ideal.mul_mono_left hle).trans_eq hj) h₁
  apply (Ideal.span_singleton_mul_right_inj hx).mp
  change line x * I = line x * J
  calc
    _ = J * bar J * I := by rw [← hj,sizeId]
    _ = I * bar J * J := by ac_rfl
    _ = _ := by rw [h₂]

#print axioms eq_of_size
end CDHDLog.Divisor
