import IdealNorm

/-! Equivalence by nonzero principal factors. This relation suffices for
composition and reduced-class uniqueness, without a Dedekind-domain API. -/
noncomputable section
namespace CDHDLog.Divisor
variable {p : ℕ} [Fact p.Prime] {f : Pol p}

def Same (I J : Ideal (Coord f)) :=
  ∃ x y : Coord f, x ≠ 0 ∧ y ≠ 0 ∧ line x * I = line y * J

variable {I J K L : Ideal (Coord f)}

theorem line_mul (x y : Coord f) : line (x*y) = line x * line y :=
  (Ideal.span_singleton_mul_span_singleton x y).symm

@[simp] theorem line_one (f : Pol p) : line (1 : Coord f) = 1 :=
  Ideal.span_singleton_one.trans Ideal.one_eq_top.symm

@[refl] theorem Same.refl (I : Ideal (Coord f)) : Same I I :=
  ⟨1,1,one_ne_zero,one_ne_zero,rfl⟩

@[symm] theorem Same.symm (h : Same I J) : Same J I := by
  obtain ⟨x,y,hx,hy,he⟩ := h
  exact ⟨y,x,hy,hx,he.symm⟩

theorem Same.principal {x : Coord f} (hx : x ≠ 0) : Same (line x) 1 :=
  ⟨1,x,one_ne_zero,hx,by rw [line_one,one_mul,mul_one]⟩

theorem Same.left (h : Same I J) (K : Ideal (Coord f)) : Same (K*I) (K*J) := by
  obtain ⟨x,y,hx,hy,he⟩ := h
  exact ⟨x,y,hx,hy,by rw [mul_left_comm,he,mul_left_comm]⟩

theorem Same.right (h : Same I J) (K : Ideal (Coord f)) : Same (I*K) (J*K) := by
  rw [mul_comm I,mul_comm J]; exact h.left _

variable [IsDomain (Coord f)]

theorem Same.trans (h : Same I J) (k : Same J K) : Same I K := by
  obtain ⟨x,y,hx,hy,he⟩ := h
  obtain ⟨u,v,hu,hv,hd⟩ := k
  refine ⟨u*x,y*v,mul_ne_zero hu hx,mul_ne_zero hy hv,?_⟩
  rw [line_mul,line_mul,mul_assoc,he,mul_left_comm,hd,mul_assoc]

theorem Same.mul (h : Same I J) (k : Same K L) : Same (I*K) (J*L) :=
  (h.right K).trans (k.left J)

theorem Same.is_line (h : Same I 1) : ∃ z : Coord f, z ≠ 0 ∧ I = line z := by
  obtain ⟨x,y,hx,hy,he⟩ := h
  rw [mul_one] at he
  have hm : y ∈ line x * I := by rw [he]; exact Ideal.mem_span_singleton_self _
  obtain ⟨z,_,hz⟩ := Ideal.mem_span_singleton_mul.mp hm
  refine ⟨z,by intro h; rw [h,mul_zero] at hz; exact hy hz.symm,?_⟩
  apply (Ideal.span_singleton_mul_right_inj hx).mp
  rw [he,← line_mul,hz]

#print axioms Same.is_line
end CDHDLog.Divisor
