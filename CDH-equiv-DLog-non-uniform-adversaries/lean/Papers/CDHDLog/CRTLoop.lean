import CRTBody
import Orders

/-! CRT reconstruction with a supplied scan on the selected primes.
Only prime divisors contribute to the oracle call budget. -/
noncomputable section
namespace CDHDLog.Machine.Public.Explicit
open Bits Bits.Regs Finset

def crtLoop (code : Fragment) := (insertOne.seq insertZero).seq (countdown (crtPass code))

def crtTime (p T : ℕ) :=
  let n := ell p ^ 4
  12*n+17 + (n*(2+passTime (limit p) T+70*n)+3)

theorem scan_budget (n N Q : ℕ) :
    (∑ i ∈ range n, if i+1 ∈ N.primeFactors then Q else 0) ≤ N.primeFactors.card*Q := by
  rw [← sum_filter,sum_const,smul_eq_mul]
  apply Nat.mul_le_mul_right
  exact card_le_card_of_injOn (fun i => i+1) (fun _ hi => (mem_filter.mp hi).2)
    (fun _ _ _ _ h => Nat.succ.inj h)

variable {p : ℕ} [Fact p.Prime] {P : Presentation p} {code : Fragment} {d T Q : ℕ}
    {u : File} {xs ys : List P.G}

theorem crt_loop_general {N : ℕ} (hN : Squarefree N) (hs : N.primeFactors ⊆ smallPrimes p)
    (hr : ResidueScan P code N d u xs ys T Q) :
    Framed P (crtLoop code) ⟨atRest ((ell p ^ 4).bits::N.bits::u),xs,ys⟩
      ⟨atRest ((d%N).bits::N.bits::N.bits::u),xs,ys⟩ (crtTime p T) (N.primeFactors.card*Q) := by
  let n := ell p ^ 4
  have he := remaining_end N.primeFactors hs
  rw [Nat.prod_primeFactors_of_squarefree hN] at he
  have hn := remaining_length N.primeFactors hs 0
  rw [he] at hn
  have ht := Framed.countdown_ok (residueState N d u) xs ys n (passTime (limit p) T)
    (fun q => if q ∈ N.primeFactors then Q else 0)
    (fun i hi => crtPass_ok hN hr (limit p) i (by have := cutoff p; unfold n at hi; omega) hn)
  unfold residueState n at ht
  simp only [remaining_start N.primeFactors hs,he,Nat.mod_one] at ht
  have hw := (insert_one n.bits (N.bits::u)).seq (insert_zero n.bits ((1:ℕ).bits::N.bits::u))
  apply ((Framed.bit hw xs ys).seq ht).mono
  · have := length_bits n
    unfold crtTime
    dsimp only
    unfold n at *
    omega
  · rw [zero_add]
    exact scan_budget _ _ _

variable {f : Pol p} {b : ℝ} (J : Jacobian f)

theorem crt_loop (hg : goodCurve b f J)
    (hr : ResidueScan P code (cardJ J) d u xs ys T Q) :
    Framed P (crtLoop code) ⟨atRest ((ell p ^ 4).bits::(cardJ J).bits::u),xs,ys⟩
      ⟨atRest ((d%cardJ J).bits::(cardJ J).bits::(cardJ J).bits::u),xs,ys⟩
      (crtTime p T) ((2*ell p+1)*Q) := by
  have hN := hg.2.2.2.2.1
  apply (crt_loop_general hN (prime_cover J hg) hr).mono le_rfl
  apply Nat.mul_le_mul_right
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ = ∏ _q ∈ (cardJ J).primeFactors, 2 := by simp
    _ ≤ ∏ q ∈ (cardJ J).primeFactors, q :=
      prod_le_prod fun q hq => (Nat.mem_primeFactors.mp hq).1.two_le
    _ = cardJ J := Nat.prod_primeFactors_of_squarefree hN
    _ ≤ _ := (order_bound J hg).le

#print axioms crt_loop
end CDHDLog.Machine.Public.Explicit
