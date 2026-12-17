import MassParameters

/-! Section 3.2. The product map is injective on the unordered sets of
distinct prime draws. A local atom yields an eligible odd squarefree integer. -/
noncomputable section
namespace CDHDLog.LocalMass
open Finset Real

def product (S : Finset ℕ) : ℕ := ∏ q ∈ S, q
def supported (L : ℝ) (q : ℕ) := q.Prime ∧ |offset (Y L) q| ≤ 4

structure Local (L : ℝ) (S : Finset ℕ) : Prop where
  size : S.card = k L
  supp : ∀ q ∈ S, supported L q
  close : |∑ q ∈ S, offset (Y L) q| ≤ delta L

variable {L : ℝ} {S : Finset ℕ} {q : ℕ}

theorem supported.logbounds (h : supported L q) :
    log (Y L) - 4 ≤ log q ∧ log q ≤ log (Y L) + 4 := by
  have ht := abs_le.mp h.2
  unfold offset at ht
  rw [log_div (Nat.cast_ne_zero.mpr h.1.ne_zero) (show Y L ≠ 0 from (exp_pos _).ne')] at ht
  constructor <;> linarith

theorem supported.bounds (r : Regular L) (h : supported L q) :
    exp (-12) * L ^ 4 ≤ q ∧ (q : ℝ) ≤ (L/2)^4 := by
  have hp : 0 < (q : ℝ) := Nat.cast_pos.mpr h.1.pos
  have hl := r.pos
  constructor
  · rw [← log_le_log_iff (by positivity) hp, log_mul (exp_pos _).ne' (by positivity),
      log_exp, log_pow]
    norm_num
    linarith [r.ylo, r.logY, h.logbounds]
  · rw [← log_le_log_iff hp (by positivity), log_pow]
    norm_num
    have hu := r.yhi
    unfold h₀ at hu
    linarith [hu, r.logY, h.logbounds]

theorem supported.odd (r : Regular L) (h : supported L q) : Odd q := by
  apply h.1.odd_of_ne_two
  intro he
  subst q
  have hh := h.logbounds
  norm_num at hh
  linarith [r.logYlo,log_two_lt_d9]

theorem Local.factors (h : Local L S) : (product S).primeFactors = S :=
  Nat.primeFactors_prod (fun q hq => (h.supp q hq).1)

theorem Local.pos (h : Local L S) : 0 < product S :=
  Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr (fun q hq => (h.supp q hq).1.ne_zero))

theorem Local.log_close (r : Regular L) (h : Local L S) :
    |log (product S / exp L)| ≤ delta L := by
  have hq : ∀ q ∈ S, (q : ℝ) ≠ 0 :=
    fun q hq => Nat.cast_ne_zero.mpr (h.supp q hq).1.ne_zero
  have ha := h.close
  unfold offset at ha
  have hl : ∀ q ∈ S, log (q / Y L) = log q - log (Y L) :=
    fun q a => log_div (hq q a) (exp_pos _).ne'
  rw [Finset.sum_congr rfl hl, sum_sub_distrib, sum_const, nsmul_eq_mul, h.size, r.exact] at ha
  rw [log_div (Nat.cast_ne_zero.mpr h.pos.ne') (exp_pos _).ne', log_exp]
  unfold product
  rw [Nat.cast_prod, log_prod hq]
  exact ha

theorem Local.near (r : Regular L) (h : Local L S) :
    |(product S : ℝ) - exp L| ≤ 2 * delta L * exp L := by
  have hl := h.log_close r
  have hp : 0 < (product S : ℝ) := Nat.cast_pos.mpr h.pos
  have hu := abs_exp_sub_one_le (hl.trans (by linarith [r.small]))
  rw [exp_log (by positivity)] at hu
  rw [← div_le_iff₀ (exp_pos _)]
  rw [show (product S : ℝ) / exp L - 1 = ((product S : ℝ) - exp L) / exp L from by
    rw [sub_div,div_self (exp_pos _).ne'], abs_div, abs_of_pos (exp_pos L)] at hu
  exact le_trans hu (by linarith)

theorem Local.lower (r : Regular L) (h : Local L S) : exp L / 2 ≤ product S := by
  nlinarith [(abs_le.mp (h.near r)).1, mul_le_mul_of_nonneg_right r.small (exp_pos L).le]

theorem Local.eligible (r : Regular L) (h : Local L S) :
    CDHDLog.eligible (exp (-12)) (exp L) (product S) := by
  refine ⟨?_,?_,?_,?_⟩
  · have hh : 2 * delta L * exp L = exp L ^ (3/4:ℝ) / 2 := by
      unfold delta
      rw [rpow_def_of_pos (exp_pos _),log_exp]
      rw [show L * (3/4:ℝ) = -L/4 + L by ring,exp_add]
      ring
    have hh' := h.near r
    rw [hh, abs_le] at hh'
    exact ⟨by linarith, by linarith⟩
  · have ho : ∀ q ∈ S, Odd q := fun q hq => (h.supp q hq).odd r
    clear h
    induction S using Finset.induction_on with
    | empty => simp [product]
    | @insert q S hq ih =>
      unfold product at *
      rw [prod_insert hq]
      exact (ho _ (mem_insert_self _ _)).mul (ih fun i hi => ho i (mem_insert_of_mem hi))
  · refine squarefree_prod_of_pairwise_isCoprime ?_ (fun q hq => (h.supp q hq).1.squarefree)
    intro q hq t ht hqt
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (h.supp q hq).1 (h.supp t ht).1).mpr hqt)
  · intro q hq hd
    rw [log_exp]
    have hm := (Nat.mem_primeFactors_of_ne_zero h.pos.ne').mpr ⟨hq,hd⟩
    rw [h.factors] at hm
    exact (h.supp q hm).bounds r

#print axioms Local.eligible
end CDHDLog.LocalMass
