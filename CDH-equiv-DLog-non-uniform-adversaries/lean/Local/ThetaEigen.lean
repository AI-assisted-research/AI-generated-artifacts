import ThetaSplit

/-! Eigencharacters for the complementary isotropic subgroups. -/
noncomputable section
namespace CDHDLog.HyperII.Series
open Period
open scoped Real ComplexConjugate

theorem odd_two_ne {p : ℕ} [Fact p.Prime] (hp : Odd p) (K : Type) [Ring K] [CharP K p] :
    (2:K) ≠ 0 := by
  intro he
  have hd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using he)
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h|h
  · exact (Fact.out : p.Prime).ne_one h
  · exact hp.not_two_dvd_nat (by rw [h])

theorem phase_div_one {k : ℤ} (hk : k ≠ 0) (m : ℤ) :
    phase (2*((m:ℝ)/k)) = 1 ↔ k ∣ m := by
  have h : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  rw [phase_one_iff]
  constructor
  · rintro ⟨i,hi⟩
    rw [mul_right_inj' (by norm_num : (2:ℝ) ≠ 0),div_eq_iff h,mul_comm] at hi
    exact ⟨i,by exact_mod_cast hi⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,by push_cast; field_simp⟩

theorem phase_div_eq {k : ℤ} (hk : k ≠ 0) (m n : ℤ) :
    phase (2*((m:ℝ)/k)) = phase (2*((n:ℝ)/k)) ↔ k ∣ (m-n) := by
  rw [← div_eq_one_iff_eq (phase_ne _),← phase_sub,← mul_sub,← sub_div,
    ← Int.cast_sub,phase_div_one hk]

variable {p : ℕ} [Fact p.Prime] {a b : ℤ} (c : CMRoots p a b)

def eigen (i : Grid p) (l : Z) :=
  phase (form c (stepV c (rep i)) (stepF c l))^(2*p)

theorem eigen_eq (i : Grid p) (l : Z) :
    eigen c i l = phase (2*((((4:ℤ)*pair a (rep i) (tr a b l) : ℤ) : ℝ)/(p:ℤ))) := by
  rw [eigen,← phase_nmul,step_pair]
  congr 1; push_cast
  have hp := p_real (p:=p)
  field_simp
  ring

theorem eigen_pow (i : Grid p) (l : Z) : (eigen c i l)^p = 1 := by
  rw [eigen_eq,← phase_nmul,phase_one_iff]
  refine ⟨4*pair a (rep i) (tr a b l),?_⟩
  have hp := p_real (p:=p)
  push_cast; field_simp

theorem tr_test {K : Type} [Field K] (a b : K) (hb : b ≠ 0) (i j : Pair K)
    (h : ∀ l, pair a i (tr a b l) = pair a j (tr a b l)) : i = j := by
  have h₁ := h (1,0)
  have h₂ := h (0,1)
  simp [pair,tr] at h₁ h₂
  have he : i.2 = j.2 := by
    apply mul_left_cancel₀ hb
    linear_combination a * h₁ - h₂
  rw [he] at h₁
  exact Prod.ext (add_right_cancel h₁) he

theorem pair_mod (a : ℤ) (m l : Z) :
    ((pair a m l : ℤ) : ZMod p) = pair (a:ZMod p) (residue p m) (residue p l) := by
  simp [pair,residue]

theorem tr_mod (a b : ℤ) (l : Z) :
    residue p (tr a b l) = tr (a:ZMod p) b (residue p l) := by simp [tr,residue]

theorem eigen_inj (hp : Odd p) (hb : (b:ZMod p) ≠ 0) :
    Function.Injective (eigen c) := by
  intro i j h
  apply tr_test (a:ZMod p) b hb
  intro l
  have he := congrFun h (rep l)
  have h₀ : (p:ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [eigen_eq,eigen_eq,phase_div_eq h₀,← CharP.intCast_eq_zero_iff (ZMod p) p,
      Int.cast_sub,sub_eq_zero,Int.cast_mul,Int.cast_mul,pair_mod,pair_mod,tr_mod,
      res_rep,res_rep,res_rep] at he
  have h₄ : (4 : ZMod p) ≠ 0 := by
    rw [show (4:ZMod p) = 2*2 by ring]
    exact mul_ne_zero (odd_two_ne hp _) (odd_two_ne hp _)
  exact mul_left_cancel₀ (by simpa using h₄ : ((4:ℤ):ZMod p) ≠ 0) he

theorem eigen_neg (hp : Odd p) (hb : (b:ZMod p) ≠ 0) {i : Grid p} (hi : i ≠ 0) :
    ∃ l, eigen c i l ≠ eigen c (-i) l := by
  by_contra! h
  have h₁ := eigen_inj c hp hb (funext h)
  have h₂ (x : ZMod p) (hx : x = -x) : x = 0 := by
    apply (mul_eq_zero.mp (show 2*x = 0 by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr hx)).resolve_left
    exact odd_two_ne hp _
  exact hi (Prod.ext (h₂ _ (congrArg Prod.fst h₁)) (h₂ _ (congrArg Prod.snd h₁)))

#print axioms eigen_inj
end CDHDLog.HyperII.Series
