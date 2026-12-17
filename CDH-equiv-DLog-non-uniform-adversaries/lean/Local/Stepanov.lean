import Auxiliary

/-! Elementary character-sum bound for the degrees needed in §4.2.
This argument uses two polynomial blocks and repeated differentiation,
independently of the external Weil estimate used in the PDF. -/
noncomputable section
namespace CDHDLog.Stepanov
open Polynomial Finset Character
open scoped Classical

private theorem dimension {p d s I J : ℕ} (h₁ : s*s ≤ p) (h₂ : 8 ≤ s)
    (hd : d ≤ s) (hi : I = p/2) (hj : J = (s+d)/2+2) :
    Fintype.card (Equations I J s d) < 2*(I*J) := by
  have ha : s+d+3 ≤ 2*J := by omega
  have hb : 2*J ≤ s+d+4 := by omega
  have he : 2*I+1 ≥ p := by omega
  have h₀ : 2*s*J + d*(s*(s-1)) ≤ (d+1)*p+4*s := by
    have hc : s*(s-1)+s = s*s := by rw [← Nat.mul_succ, show (s-1).succ = s by omega]
    nlinarith [Nat.mul_le_mul_left s hb, Nat.mul_le_mul_left (d+1) h₁,
      congrArg (fun x => d*x) hc]
  have hn : (d+1)*p+4*s < 2*I*(d+3) := by
    nlinarith [Nat.mul_le_mul_right (d+3) he]
  have hdim := equation_count I J s d
  nlinarith [Nat.mul_le_mul_left (2*I) ha]

private theorem degree_estimate {p d s I J : ℕ}
    (hi : I = p/2) (hj : J = (s+d)/2+2) :
    2*(I + (J-1)*p + d*I) ≤ p*(s+2*d+3) := by
  have he : 2*I ≤ p := by omega
  have hh : 2*(J-1) ≤ s+d+2 := by omega
  nlinarith [Nat.mul_le_mul_right p hh, Nat.mul_le_mul_left d he]

variable {p : ℕ} [Fact p.Prime] {f : Pol p}

def fiber (f : Pol p) (v : ZMod p) :=
  univ.filter (fun x => f.eval x ≠ 0 ∧ f.eval x ^ (p/2) = v)

theorem fiber_bound (hf : Squarefree f) (hd : 1 ≤ f.natDegree)
    (hbig : 8 ≤ p.sqrt) (hsmall : f.natDegree ≤ p.sqrt)
    (v : ZMod p) :
    2 * ((fiber f v).card : ℝ) ≤ p +
      (2 * (f.natDegree : ℝ) + 3) * (Real.sqrt p + 2) := by
  let s := p.sqrt
  let d := f.natDegree
  let J := (s+d)/2+2
  have ht := Nat.sqrt_le p
  have hs : s < p := by unfold s; nlinarith
  have hc := dimension ht hbig hsmall (I := p/2) rfl (J := J) rfl
  have hcnt := count_values v hf hd (by omega : 2*(p/2) ≤ p) hs hc (fiber f v)
    (fun x hx => (mem_filter.mp hx).2)
  have he : 2*((fiber f v).card * s) ≤ p*(s+2*f.natDegree+3) :=
    (Nat.mul_le_mul_left 2 hcnt).trans (degree_estimate rfl rfl)
  have he' : (2:ℝ) * ((fiber f v).card * (s:ℝ)) ≤
      p * ((s:ℝ)+2*f.natDegree+3) := by exact_mod_cast he
  have hl : (s:ℝ) ≤ Real.sqrt p := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [sq]; exact_mod_cast ht
  have hu : p ≤ s*(s+2) := by
    have := Nat.lt_succ_sqrt p
    unfold s
    nlinarith
  have hr : (p:ℝ) ≤ s*(Real.sqrt p+2) :=
    (show (p:ℝ) ≤ s*((s:ℝ)+2) by exact_mod_cast hu).trans (by gcongr)
  have hpos : (0:ℝ) < s := by exact_mod_cast (show 0 < p.sqrt by omega)
  apply le_of_mul_le_mul_right _ hpos
  linarith [mul_le_mul_of_nonneg_right hr
    (by positivity : 0 ≤ 2 * (f.natDegree:ℝ) + 3)]

private theorem signed_bound (hf : Squarefree f) (hd : 1 ≤ f.natDegree)
    (hbig : 8 ≤ p.sqrt) (hsmall : 4 * f.natDegree ≤ p.sqrt)
    (v : ZMod p) (s : ℝ) (hv : (v = 1 ∧ s = 1) ∨ (v = -1 ∧ s = -1)) :
    s * (∑ x : ZMod p, chi (f.eval x)) ≤
      (2 * (f.natDegree : ℝ) + 6) * Real.sqrt p := by
  have hv' (x : ZMod p) : s * chi (f.eval x) ≤
      2 * (if x ∈ fiber f v then (1:ℝ) else 0) - 1 +
      (if x ∈ f.roots.toFinset then (1:ℝ) else 0) := by
    by_cases hz : f.eval x = 0
    · simp [chi,hz,fiber,mem_roots hf.ne_zero,IsRoot]
    have hn : x ∉ f.roots.toFinset := by simp [mem_roots hf.ne_zero,IsRoot,hz]
    rw [ite_eq_right hn,add_zero]
    by_cases h : IsSquare (f.eval x)
    · have h₁ := (ZMod.euler_criterion p hz).mp h
      rw [chi_square hz h]
      rcases hv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · simp [fiber,hz,h₁]; norm_num
      · split <;> norm_num
    · have h₁ := (ZMod.pow_div_two_eq_neg_one_or_one p hz).resolve_left
        (fun e => h ((ZMod.euler_criterion p hz).mpr e))
      rw [chi_nonsquare h]
      rcases hv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · split <;> norm_num
      · simp [fiber,hz,h₁]; norm_num
  have hsum := sum_le_sum (s := univ) (fun x _ => hv' x)
  rw [← mul_sum,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_boole,sum_boole,sum_const,
    card_univ,ZMod.card,nsmul_eq_mul] at hsum
  simp only [filter_mem_eq_inter,univ_inter,mul_one] at hsum
  have hz : (f.roots.toFinset.card : ℝ) ≤ f.natDegree := by
    exact_mod_cast (Multiset.toFinset_card_le _).trans (card_roots' f)
  have hl : (p.sqrt:ℝ) ≤ Real.sqrt p := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [sq]; exact_mod_cast Nat.sqrt_le p
  have h₁ : (4:ℝ) * f.natDegree ≤ p.sqrt := by exact_mod_cast hsmall
  have h₂ : (8:ℝ) ≤ p.sqrt := by exact_mod_cast hbig
  linarith [fiber_bound hf hd hbig (by omega) v]

theorem bound (hf : Squarefree f) (hd : 1 ≤ f.natDegree)
    (hbig : 8 ≤ p.sqrt) (hsmall : 4 * f.natDegree ≤ p.sqrt) :
    |∑ x : ZMod p, chi (f.eval x)| ≤
      (2 * (f.natDegree : ℝ) + 6) * Real.sqrt p := by
  exact abs_le.mpr ⟨by linarith [signed_bound hf hd hbig hsmall (-1) (-1) (Or.inr ⟨rfl,rfl⟩)],
    by simpa using signed_bound hf hd hbig hsmall 1 1 (Or.inl ⟨rfl,rfl⟩)⟩

#print axioms bound
end CDHDLog.Stepanov
