import PoweredField

/-! HyperII 7.1, 8.2. Construct and orient the roots in the complex plane.
The upper root with larger real part and the lower root with smaller real
part will define the two embeddings for the polarization. -/
noncomputable section
namespace CDHDLog.HyperII
open scoped ComplexConjugate
variable {p : ℕ} {a b : ℤ}

private theorem real_traces (hr : regular p a b) :
    ∃ t s : ℝ, t+s = a ∧ t*s = b ∧ s < t ∧ t^2 ≤ 4*p ∧ s^2 ≤ 4*p := by
  obtain ⟨_,_,hl,hm,hu,hd,_⟩ := hr
  let d := Real.sqrt ((a:ℝ)^2-4*b)
  have hd' : (a:ℝ)^2-4*b ≠ 0 := by
    intro he
    have hh : a^2-4*b=0 := by exact_mod_cast he
    exact hd (by rw [hh]; exact ⟨0,by simp⟩)
  have hp : (0:ℝ) < (a:ℝ)^2-4*b := lt_of_le_of_ne (by linarith) hd'.symm
  have hh : d^2 = (a:ℝ)^2-4*b := Real.sq_sqrt hp.le
  have hpos : 0 < d := Real.sqrt_pos_of_pos hp
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ p by positivity)
  have ha := sq_abs (a:ℝ)
  have h₀ : |(a:ℝ)| ≤ 4*Real.sqrt p := by
    nlinarith [Real.sqrt_nonneg p,abs_nonneg (a:ℝ)]
  have h₁ : d ≤ 4*Real.sqrt p-|(a:ℝ)| := by nlinarith
  have h₂ := le_abs_self (a:ℝ)
  have h₃ := neg_le_abs (a:ℝ)
  refine ⟨(a+d)/2,(a-d)/2,by ring,by nlinarith,by linarith,?_,?_⟩
  · have := sq_le_sq' (show -(2*Real.sqrt p) ≤ (a+d)/2 by linarith)
      (show (a+d)/2 ≤ 2*Real.sqrt p by linarith)
    nlinarith
  · have := sq_le_sq' (show -(2*Real.sqrt p) ≤ (a-d)/2 by linarith)
      (show (a-d)/2 ≤ 2*Real.sqrt p by linarith)
    nlinarith

def upper (p : ℕ) (t : ℝ) : ℂ := ⟨t/2,Real.sqrt (4*p-t^2)/2⟩

theorem upper_pair {t : ℝ} (ht : t^2 ≤ 4*p) :
    upper p t + conj (upper p t) = (t:ℂ) ∧ upper p t * conj (upper p t) = p ∧
      0 ≤ (upper p t).im := by
  have hs := Real.sq_sqrt (sub_nonneg.mpr ht)
  refine ⟨?_,?_,?_⟩
  · apply Complex.ext <;> simp [upper]
  · apply Complex.ext
    · simp [upper]
      nlinarith
    · simp [upper]; ring
  · exact div_nonneg (Real.sqrt_nonneg _) (by norm_num)

theorem complex_roots (hr : regular p a b) :
    ∃ x u : ℂ, Quartet p a b x (conj x) u (conj u) ∧
      0 < x.im ∧ u.im < 0 ∧ u.re < x.re := by
  obtain ⟨t,s,ha,hb,hst,ht,hs⟩ := real_traces hr
  obtain ⟨ht₁,ht₂,ht₃⟩ := upper_pair ht
  obtain ⟨hs₁,hs₂,hs₃⟩ := upper_pair hs
  let x := upper p t
  let u := conj (upper p s)
  have hh : Quartet p a b x (conj x) u (conj u) := by
    unfold x u
    rw [starRingEnd_self_apply]
    refine ⟨ht₂,by rw [mul_comm,hs₂],?_,?_⟩
    · rw [ht₁,add_comm (conj _),hs₁]; exact_mod_cast ha
    · rw [ht₁,add_comm (conj _),hs₁]; exact_mod_cast hb
  have hn : (x-conj x)*(u-conj u) ≠ 0 := by
    intro hz
    have hd := hh.cross
    rw [hz,zero_pow (by decide : 2 ≠ 0)] at hd
    exact hr.2.2.2.2.2.2 (by
      rw [show (b+4*(p:ℤ))^2-4*(p:ℤ)*a^2 = 0 by exact_mod_cast hd.symm]
      exact ⟨0,by simp⟩)
  have hne (z : ℂ) (h : z.im = 0) : z-conj z = 0 :=
    sub_eq_zero.mpr (Complex.ext rfl (by simp [h]))
  refine ⟨x,u,hh,lt_of_le_of_ne ht₃ ?_,lt_of_le_of_ne ?_ ?_,?_⟩
  · exact fun hz => hn (by rw [hne x hz.symm,zero_mul])
  · simpa only [u,Complex.conj_im,neg_nonpos] using hs₃
  · exact fun hz => hn (by rw [hne u hz,mul_zero])
  · change s/2 < t/2
    linarith

#print axioms complex_roots
end CDHDLog.HyperII
