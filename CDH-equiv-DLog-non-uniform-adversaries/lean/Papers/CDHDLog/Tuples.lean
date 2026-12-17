import Distinct

/-! Section 3.2, p. 4. Expand powers of φ and bound the weight of
every product fiber, including repeated prime draws. -/
noncomputable section
namespace CDHDLog.LocalMass
open Finset Real

def draws (L : ℝ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n+1 => (primes L ×ˢ draws L n).image (fun x => x.1 :: x.2)

variable {L : ℝ} {w : ℝ → ℝ} {r : ℕ} {l : List ℕ}

theorem mem_draws : l ∈ draws L r ↔ l.length = r ∧ ∀ q ∈ l, q ∈ primes L := by
  induction r generalizing l with
  | zero => cases l <;> simp [draws]
  | succ n ih =>
    cases l with
    | nil => simp [draws]
    | cons q l =>
      simp [draws,ih]
      tauto

theorem draws_prime (hl : l ∈ draws L r) : ∀ q ∈ l, Nat.Prime q :=
  fun q hq => (mem_primes.mp ((mem_draws.mp hl).2 q hq)).1

theorem draws_pos (hl : l ∈ draws L r) : 0 < l.prod :=
  List.prod_pos (fun q hq => (draws_prime hl q hq).pos)

theorem power_sum {R : Type} [CommSemiring R] (v : ℕ → R) (L : ℝ) (r : ℕ) :
    (∑ q ∈ primes L, v q)^r = ∑ l ∈ draws L r, (l.map v).prod := by
  induction r with
  | zero => simp [draws]
  | succ n ih =>
    have hi : Function.Injective (fun x : ℕ × List ℕ => x.1 :: x.2) := by
      rintro ⟨q,l⟩ ⟨q',l'⟩ h
      simpa using h
    rw [pow_succ',ih,sum_mul_sum,draws,sum_image hi.injOn,sum_product]
    simp

def m (w : ℝ → ℝ) (L : ℝ) (l : List ℕ) : ℝ := (l.map (a w L)).prod

theorem m_sum (hw : Density w) (hz : 0 < Z w (Y L)) (r : ℕ) :
    ∑ l ∈ draws L r, m w L l = 1 := by
  unfold m
  rw [← power_sum,sum_a hw hz,one_pow]

theorem m_nonneg (hw : Density w) (hz : 0 < Z w (Y L)) (l : List ℕ) : 0 ≤ m w L l := by
  apply List.prod_nonneg
  intro u hu
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hu
  exact a_nonneg hw hz q

theorem m_bound {A : ℝ} (hw : Density w) (hz : 0 < Z w (Y L)) (hp : 0 ≤ A)
    (ha : ∀ q ∈ primes L, a w L q ≤ A) (hl : l ∈ draws L r) :
    m w L l ≤ A^r := by
  obtain ⟨rfl,hh⟩ := mem_draws.mp hl
  clear hl
  induction l with
  | nil => simp [m]
  | cons q l ih =>
    rw [show m w L (q::l) = a w L q * m w L l by simp [m],List.length_cons,pow_succ']
    exact mul_le_mul (ha q (hh q (by simp))) (ih (fun u hu => hh u (by simp [hu])))
      (m_nonneg hw hz _) hp

theorem fiber_bound {A : ℝ} (hw : Density w) (hz : 0 < Z w (Y L)) (hp : 0 ≤ A)
    (ha : ∀ q ∈ primes L, a w L q ≤ A) (hl : l ∈ draws L r) :
    ∑ t ∈ draws L r with t.prod = l.prod, m w L t ≤ r.factorial * A^r := by
  let U := (draws L r).filter (fun t => t.prod = l.prod)
  have hc : U.card ≤ r.factorial := by
    have hu : U ⊆ l.permutations.toFinset := by
      intro t ht
      obtain ⟨ht,he⟩ := mem_filter.mp ht
      rw [List.mem_toFinset, List.mem_permutations]
      exact perm_of_prod_eq_prod he
        (fun q hq => Nat.prime_iff.mp (draws_prime ht q hq))
        (fun q hq => Nat.prime_iff.mp (draws_prime hl q hq))
    simpa [List.length_permutations,(mem_draws.mp hl).1] using
      (card_le_card hu).trans l.permutations.toFinset_card_le
  calc
    _ ≤ ∑ _ ∈ U, A^r := sum_le_sum fun t ht => m_bound hw hz hp ha (mem_filter.mp ht).1
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

def shift (L : ℝ) (r : ℕ) (l : List ℕ) : ℝ := log l.prod - r * log (Y L)

theorem z_prod (hl : l ∈ draws L r) (t : ℝ) :
    (l.map (z w L t)).prod = m w L l * phase t (shift L r l) := by
  obtain ⟨rfl,hh⟩ := mem_draws.mp hl
  clear hl
  induction l with
  | nil => simp [shift,m,phase]
  | cons q l ih =>
    have hq := (mem_primes.mp (hh q (by simp))).1
    have hl : l ∈ draws L l.length := mem_draws.mpr ⟨rfl,fun u hu => hh u (by simp [hu])⟩
    have hp : (l.prod:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (draws_pos hl).ne'
    rw [List.map_cons,List.prod_cons,ih (mem_draws.mp hl).2]
    have hs : shift L (q::l).length (q::l) = offset (Y L) q + shift L l.length l := by
      unfold shift offset
      rw [List.length_cons,List.prod_cons,Nat.cast_mul,log_mul (Nat.cast_ne_zero.mpr hq.ne_zero) hp,
        log_div (Nat.cast_ne_zero.mpr hq.ne_zero) (show Y L ≠ 0 from (exp_pos _).ne')]
      push_cast
      ring
    rw [hs,show m w L (q::l) = a w L q * m w L l by simp [m]]
    unfold z phase
    rw [Complex.ofReal_add,mul_add,Complex.exp_add,Complex.ofReal_mul]
    ring

theorem phi_power (hw : Density w) (L t : ℝ) (r : ℕ) :
    phi w (Y L) t ^ r =
      ∑ l ∈ draws L r, (m w L l : ℂ) * phase t (shift L r l) := by
  rw [← sum_z hw,power_sum]
  exact sum_congr rfl fun l hl => z_prod hl t

#print axioms fiber_bound
#print axioms phi_power
end CDHDLog.LocalMass
