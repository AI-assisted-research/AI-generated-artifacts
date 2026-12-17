import OrderTest

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5.2. Countdown invariant for order discovery by tests (M/q)·B.
The product of all selected primes above the counter fits in the same
public size bound as the product M of all candidates.
-/
noncomputable section
namespace CDHDLog.Machine.Public.Explicit
open Bits Bits.Regs Finset
open scoped Classical

def productAll (p : ℕ) := ∏ q ∈ smallPrimes p, q
def limit (p : ℕ) := weight p + (ell p ^ 4 + 1)^2

variable {p : ℕ}

theorem cutoff (p : ℕ) : ell p ^ 4 + 1 ≤ limit p := by
  unfold limit
  nlinarith [Nat.zero_le (weight p)]

theorem large (p : ℕ) : weight p ≤ limit p := Nat.le_add_right _ _

theorem product_length (p : ℕ) : (productAll p).bits.length ≤ limit p := by
  have h := primeTail_length (ell p ^ 4) 0
  rw [primeTail_end] at h
  exact h.trans (Nat.le_add_left _ _)

def remaining (S : Finset ℕ) (i : ℕ) := ∏ q ∈ S.filter (i < ·), q

theorem remaining_start (S : Finset ℕ) (hS : S ⊆ smallPrimes p) :
    remaining S (ell p ^ 4) = 1 := by
  apply prod_eq_one
  intro q hq
  obtain ⟨hm,hgt⟩ := mem_filter.mp hq
  have := mem_range.mp (mem_filter.mp (hS hm)).1
  omega

theorem remaining_end (S : Finset ℕ) (hS : S ⊆ smallPrimes p) :
    remaining S 0 = ∏ q ∈ S, q := by
  rw [remaining,filter_eq_self.mpr]
  exact fun q hq => (smallPrimes_prime q (hS hq)).pos

theorem remaining_length (S : Finset ℕ) (hS : S ⊆ smallPrimes p) (i : ℕ) :
    (remaining S i).bits.length ≤ limit p := by
  have hpos : 0 < productAll p := prod_pos fun q hq => (smallPrimes_prime q hq).pos
  have hd : remaining S i ∣ productAll p :=
    prod_dvd_prod_of_subset _ _ (fun x => x) ((filter_subset _ _).trans hS)
  exact (bits_mono (Nat.le_of_dvd hpos hd)).trans (product_length p)

theorem remaining_step (S : Finset ℕ) (i : ℕ) :
    remaining S i = if i+1 ∈ S then (i+1)*remaining S (i+1) else remaining S (i+1) := by
  unfold remaining
  split_ifs with h
  · have he : S.filter (i < ·) = insert (i+1) (S.filter (i+1 < ·)) := by
      ext q
      simp only [mem_insert,mem_filter]
      by_cases hq : q = i+1
      · subst q; simp [h]
      · simp only [hq,false_or,show i < q ↔ i+1 < q by omega]
    rw [he,prod_insert (by simp)]
  · have he : S.filter (i < ·) = S.filter (i+1 < ·) := by
      ext q
      simp only [mem_filter]
      by_cases hq : q = i+1
      · subst q; simp [h]
      · simp only [show i < q ↔ i+1 < q by omega]
    rw [he]

variable [Fact p.Prime] {f : Pol p} (J : Jacobian f) (x : Reduced f)

theorem selected_step (i : ℕ) (hi : i < ell p ^ 4) :
    let := J.law
    let S := discover x (smallPrimes p)
    let z := remaining S (i+1)
    remaining S i = if (i+1).Prime then
      (if (productAll p / (i+1)) • x = 0 then z else (i+1)*z) else z := by
  let := J.law
  dsimp only
  rw [remaining_step]
  have hq : i+1 ∈ smallPrimes p ↔ (i+1).Prime := by simp [smallPrimes,hi]
  simp only [show i+1 ∈ discover x (smallPrimes p) ↔
    (i+1).Prime ∧ (productAll p/(i+1)) • x ≠ 0 from (mem_filter.trans (and_congr_left' hq))]
  split_ifs <;> tauto

#print axioms selected_step
end CDHDLog.Machine.Public.Explicit
