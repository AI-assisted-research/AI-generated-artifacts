import CRTKeep
import FramedCountdown
import OrderTail

/-! Countdown invariant for CRT reconstruction. A scan runs only on prime
divisors and restores the visible group state. The accumulator is the
canonical residue modulo the product of already visited divisors. -/
noncomputable section
namespace CDHDLog.Machine.Public.Explicit
open Bits Bits.Regs Finset

variable {p : ℕ} [Fact p.Prime] {P : Presentation p}

def ResidueScan (P : Presentation p) (code : Fragment) (N d : ℕ) (u : File)
    (xs ys : List P.G) (T Q : ℕ) : Prop :=
  ∀ q ∈ N.primeFactors, ∀ z L : ℕ, z < L → L ≤ N →
    Framed P code ⟨atRest (q.bits::z.bits::L.bits::N.bits::u),xs,ys⟩
      ⟨atRest ((d%q).bits::q.bits::z.bits::L.bits::N.bits::u),xs,ys⟩ T Q

def crtPass (code : Fragment) := factorFlag.seq (branch 0 (fun _ => false)
  fun yes => if yes then code.seq keepUpdate else pass 0)

def passTime (K T : ℕ) := 7000*K^3+(1+(T+4010000*K^3))

def residueState (N d : ℕ) (u : File) (i : ℕ) : File :=
  let L := remaining N.primeFactors i
  (d%L).bits::L.bits::N.bits::u

theorem remaining_cofactor {N : ℕ} (hN : Squarefree N) (i : ℕ) :
    0 < remaining N.primeFactors i ∧ remaining N.primeFactors i ≤ N := by
  have hd : remaining N.primeFactors i ∣ N := by
    conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hN]
    exact prod_dvd_prod_of_subset _ _ (fun x => x) (filter_subset _ _)
  have hn := Nat.pos_of_ne_zero hN.ne_zero
  exact ⟨Nat.pos_of_dvd_of_pos hd hn,Nat.le_of_dvd hn hd⟩

theorem remaining_coprime {N q : ℕ} (hq : q ∈ N.primeFactors) :
    Nat.Coprime q (remaining N.primeFactors q) := by
  apply Nat.Coprime.prod_right
  intro t ht
  obtain ⟨ht,hlt⟩ := mem_filter.mp ht
  exact (Nat.coprime_primes (Nat.mem_primeFactors.mp hq).1 (Nat.mem_primeFactors.mp ht).1).mpr hlt.ne

variable {code : Fragment} {N d T Q : ℕ} {u : File} {xs ys : List P.G}

theorem crtPass_ok (hN : Squarefree N) (hs : ResidueScan P code N d u xs ys T Q)
    (K i : ℕ) (hk : i+1+1 ≤ K) (hn : N.bits.length ≤ K) :
    Framed P (crtPass code) ⟨atRest ((i+1).bits::residueState N d u (i+1)),xs,ys⟩
      ⟨atRest ((i+1).bits::residueState N d u i),xs,ys⟩ (passTime K T)
      (if i+1 ∈ N.primeFactors then Q else 0) := by
  let L := remaining N.primeFactors (i+1)
  obtain ⟨hpos,hle⟩ := remaining_cofactor hN (i+1)
  have hd : d%L < L := Nat.mod_lt _ hpos
  have ht := factorFlag_ok (i+1) (d%L) L N K u (by omega) hd hle hk hn
  unfold crtPass passTime
  rw [← zero_add (if i+1 ∈ N.primeFactors then Q else 0)]
  apply (Framed.bit ht xs ys).seq
  apply Framed.exit (bit:=decide (i+1 ∈ N.primeFactors)) (rest:=[]) rfl rfl
  simp only [flagged,set0,residueState]
  rw [remaining_step N.primeFactors i]
  by_cases h : i+1 ∈ N.primeFactors
  · simp only [ite_true,h]
    have h₁ := hs (i+1) h (d%L) L hd hle
    have h₂ := keepUpdate_ok d (i+1) L K (N.bits::u) (Nat.mem_primeFactors.mp h).1
      (remaining_coprime h) hpos (by have := length_bits (i+1); omega)
      ((bits_mono hle).trans hn)
    exact h₁.seq (Framed.bit h₂ xs ys)
  · simp only [ite_false,h]
    have hh := pass_ok (atRest ((i+1).bits::(d%L).bits::L.bits::N.bits::u)) 0
    exact Framed.bit (hh.mono (by have : K ≤ K^3 := Nat.le_self_pow (by decide) _; omega)) xs ys

#print axioms crtPass_ok
end CDHDLog.Machine.Public.Explicit
