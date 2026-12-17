import Primorial
import PreparedRecovery

/-! Compute the public product M of all candidate primes for order discovery. -/
noncomputable section
namespace CDHDLog.Machine.Public.Bits.Regs

def squareTop := (pick 0).seq multiply

theorem squareTop_ok (n : ℕ) (r : File) :
    BitEffect squareTop (atRest (n.bits::r)) (atRest ((n^2).bits::r))
      (6000*(n.bits.length+1)^2) := by
  have hh := (pick_ok [] n.bits r).seq (multiply_ok n n r)
  simp only [load] at hh
  rw [pow_two]
  exact hh.mono (by nlinarith)

def primeInputs := (((pick 1).seq squareTop).seq squareTop).seq primorial

def withPrimes (p : ℕ) (σ : Word) : File :=
  (∏ q ∈ smallPrimes p, q).bits :: publicInputs p σ

theorem primeInputs_ok {p : ℕ} [Fact p.Prime] (hp : 2 < p) (σ : Word) :
    BitEffect primeInputs (atRest (publicInputs p σ)) (atRest (withPrimes p σ))
      (40000*(ell p+1)^2 + 9300*(ell p ^ 4+1)^5) := by
  let a := parse p σ
  have h₁ := pick_ok [p.bits] (ell p).bits
    [(a 0).val.bits,(a 1).val.bits,(a 2).val.bits,(a 3).val.bits]
  have h₂ := squareTop_ok (ell p) (publicInputs p σ)
  have h₃ := squareTop_ok (ell p ^ 2) (publicInputs p σ)
  rw [← pow_mul,show 2*2=4 by decide] at h₃
  have h₄ := primorial_ok (ell p ^ 4) (publicInputs p σ)
  rw [primeTail_end] at h₄
  have ht := ((h₁.seq h₂).seq h₃).seq h₄
  simp only [load,order_length hp] at ht
  apply ht.mono
  apply Nat.add_le_add_right
  have hm := mul_length (ell p) (ell p)
  rw [← pow_two] at hm
  nlinarith [length_bits (ell p)]

#print axioms primeInputs_ok
end CDHDLog.Machine.Public.Bits.Regs

namespace CDHDLog
open Circuits Filter Machine Machine.Public Machine.Public.Bits.Regs

def PrimorialRecovery : Prop :=
  ∀ b : ℝ, 0 < b → ∃ (code : Fragment) (time : Polynomial ℕ) (C : ℕ),
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∀ σ : Bits, σ.length = 4 * ell p →
      let f := quintic (parse p σ)
      ∀ (J : Jacobian f) (c : Fin (ell p) → ZMod p),
        goodCurve b f J → coordinates J c → ∀ (P : Presentation p) (x : ZMod p),
          ∃ y : Frame P.G, y.bits 3 = x.val.bits ∧
            Effect P code ⟨atRest (withPrimes p σ),[P.g,P.label x],[]⟩ y
              (time.eval (ell p)) (C * ell p ^ 4)

theorem prepared_of_primorial (h : PrimorialRecovery) : PreparedRecovery := by
  intro b hb
  obtain ⟨code,time,C,he⟩ := h b hb
  refine ⟨primeInputs.seq code,Polynomial.C 40000 * (Polynomial.X + 1)^2 +
    Polynomial.C 9300 * (Polynomial.X^4+1)^5 + time,C,?_⟩
  filter_upwards [he,eventually_gt_atTop 2] with p hp hp'
  intro inst σ hs f J c hg hc P x
  obtain ⟨y,hy,hr⟩ := hp σ hs J c hg hc P x
  refine ⟨y,hy,?_⟩
  have ht := (primeInputs_ok hp' σ p P [P.g,P.label x] []).seq hr
  rw [zero_add] at ht
  simpa only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_one] using ht

theorem theorem1_of_primorial (lpp : LPP) (h : PrimorialRecovery) : Theorem1 :=
  theorem1_of_prepared lpp (prepared_of_primorial h)

#print axioms theorem1_of_primorial
end CDHDLog
