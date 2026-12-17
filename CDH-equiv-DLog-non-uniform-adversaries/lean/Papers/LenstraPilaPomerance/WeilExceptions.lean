import OddQuartic

/-! The only possible multiple of p is b=−p. The corresponding orders
belong to an explicit image of an integer interval of size at most p. -/
noncomputable section
namespace CDHDLog.HyperII

def excluded (p : ℕ) :=
  (Finset.Icc (-(p:ℤ)/4) ((p:ℤ)/4)).image (fun a => (order p a (-(p:ℤ))).toNat)

theorem excluded_card {p : ℕ} (hp : 8100 < p) : (excluded p).card ≤ p := by
  refine Finset.card_image_le.trans ?_
  rw [Int.card_Icc]
  omega

theorem ordinary {p m : ℕ} (hp : 8100 < p) (hm : m ∉ excluded p)
    {a b : ℤ} (hb : Odd b) (hl : -2*(p:ℤ)-1 ≤ b) (hu : b ≤ 0)
    (he : order p a b = m) (ha : |(a:ℝ)| ≤ 3*Real.sqrt p/4) : ¬ (p:ℤ) ∣ b := by
  rintro ⟨k,hk⟩
  have hp' : (8100:ℤ)<p := by omega
  have heq : b = -(p:ℤ) := by
    have hu' : k ≤ 0 := by nlinarith
    have hl' : -2 ≤ k := by nlinarith
    obtain ⟨w,hw⟩ := hb
    interval_cases k <;> norm_num at hk <;> omega
  have ha' : |a| * 4 ≤ (p:ℤ) := by
    have hx : (8100:ℝ)<p := by exact_mod_cast hp
    have hy : 90 ≤ Real.sqrt p := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ p by positivity),Real.sqrt_nonneg p]
    have hh : |(a:ℝ)| * 4 ≤ p := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ p by positivity)]
    exact_mod_cast hh
  apply hm
  refine Finset.mem_image.mpr ⟨a,Finset.mem_Icc.mpr ?_,?_⟩
  · have := le_abs_self a
    have := neg_le_abs a
    omega
  · rw [← heq,he,Int.toNat_natCast]

theorem regular_of_bounds {p : ℕ} (hp : 8100 < p) (hp' : Odd (p:ℤ))
    {a b : ℤ} (ha : Odd a) (hb : Odd b) (hl : -2*(p:ℤ)-1 ≤ b) (hu : b ≤ 0)
    (ht : |(a:ℝ)| ≤ 3*Real.sqrt p/4) (ho : ¬ (p:ℤ) ∣ b) :
    regular p a b := by
  have hx : (8100:ℝ)<p := by exact_mod_cast hp
  have hl' : -2*(p:ℝ)-1 ≤ b := by exact_mod_cast hl
  have hu' : (b:ℝ) ≤ 0 := by exact_mod_cast hu
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ p by positivity)
  have he : Odd (b+4*(p:ℤ)) := by
    obtain ⟨k,hk⟩ := hb
    exact ⟨k+2*p,by omega⟩
  refine ⟨ha,ho,?_,?_,?_,odd_nonsquare ha hb,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg p)]
  · nlinarith [sq_nonneg (a:ℝ)]
  · nlinarith [sq_le_sq' (abs_le.mp ht).1 (abs_le.mp ht).2]
  · rw [mul_assoc]
    exact odd_nonsquare he (hp'.mul ha.pow)

theorem odd_orders (p : ℕ) [Fact p.Prime] (hp : 8100 < p) :
    ∃ E : Finset ℕ, E.card ≤ p ∧
      ∀ m : ℕ, (m:ℝ) ∈ interval ((p:ℝ)^2) → Odd m → m ∉ E →
        ∃ a b : ℤ, regular p a b ∧ Odd b ∧ order p a b = m := by
  refine ⟨excluded p,excluded_card hp,fun m hm ho hn => ?_⟩
  obtain ⟨a,b,ha,hb,hl,hu,he⟩ := coefficients p m ho
  have ht := trace_bound p m hp hm hl hu he
  have hd := ordinary hp hn hb hl hu he ht
  have hp' : Odd (p:ℤ) := by
    exact_mod_cast (Fact.out : p.Prime).odd_of_ne_two (by omega)
  exact ⟨a,b,regular_of_bounds hp hp' ha hb hl hu ht hd,hb,he⟩

#print axioms odd_orders
end CDHDLog.HyperII
