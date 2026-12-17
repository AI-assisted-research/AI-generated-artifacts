import RootState

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5.1. The square-root instruction stream depends only on p. Matching
the residual-correction loop to the checked label semantics in Roots.
-/
noncomputable section
namespace CDHDLog.Machine.RootCode
open Phase Implicit
open scoped Classical
variable {p : ℕ} [Fact p.Prime] (P : Presentation p)

def digits (n : ℕ) := n.bits.reverse.flatMap fun b => [false,b]

def corrections : ℕ → List Bool
  | 0 => []
  | k+1 => List.replicate k false ++ true :: corrections k

def schedule (p : ℕ) := digits (oddPart p / 2) ++ true :: corrections (depth p)

theorem power_phase (n : ℕ) (u v : ZMod p) :
    (digits n).foldl next (start u v 1) = start u v (v^n) := by
  induction n using Nat.binaryRec' with
  | zero => simp [digits]
  | bit a n hn ih =>
    have he : digits (Nat.bit a n) = digits n ++ [false,a] := by
      simp [digits,Nat.bits_append_bit n a hn]
    rw [he,List.foldl_append,ih]
    cases a <;> simp [next,Nat.bit,two_mul,pow_add,pow_succ']

theorem repeat_phase (k : ℕ) (u w r q : ZMod p) :
    (List.replicate k false).foldl next (work u w r q) = work u w r (q^(2^k)) := by
  induction k generalizing q with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ,List.foldl_cons,next,ih,← sq,← pow_mul,← pow_succ']

theorem correction_phase (k : ℕ) (u w r : ZMod p) :
    P.label (slots ((corrections k).foldl next (work u w r w)) 3) =
      (correct (cdh P) P.g k (P.label u) (P.label w) (P.label r)).1 := by
  induction k generalizing u w r with
  | zero => rfl
  | succ k ih =>
    rw [corrections,List.foldl_append,repeat_phase,List.foldl_cons,next]
    simp only [correct,(power_correct P w (2^k)).1,product]
    have he : P.label (w^(2^k)) = P.g ↔ w^(2^k) = 1 := by
      rw [← one_label P,P.label.injective.eq_iff]
    simp only [he]
    split <;> apply ih

def init (ξ v : ZMod p) := start (ξ ^ oddPart p) v 1

/-- Only the handle of v is private. For nonzero v this computes exactly
the sign choice made by the square-root algorithm in Roots.lean. -/
theorem scheduled (ξ v : ZMod p) (hv : v ≠ 0) :
    P.label (slots ((schedule p).foldl next (init ξ v)) 3) = (sqrtLabel P ξ (P.label v)).1 := by
  have hp := (Fact.out : p.Prime).one_lt
  have hm : Odd (oddPart p) := Nat.not_even_iff_odd.mp (by
    rw [even_iff_two_dvd]
    exact Nat.not_dvd_ordCompl Nat.prime_two (show p / 2 ≠ 0 by omega))
  let m := oddPart p
  have hm' : m / 2 + m / 2 + 1 = m := by rw [Nat.odd_iff] at hm; unfold m; omega
  have he : v * (v^(m/2) * v^(m/2)) = v^m := by rw [← pow_add,← pow_succ',hm']
  have hr : v * v^(m/2) = v^((m+1)/2) := by rw [← pow_succ',show m/2+1 = (m+1)/2 by omega]
  rw [schedule,List.foldl_append,init,power_phase,List.foldl_cons,next,he,hr,correction_phase]
  simp only [sqrtLabel, P.label.injective.eq_iff,hv,ite_false,m,(power_correct P ξ (oddPart p)).1,
    (power_correct P v (oddPart p)).1,(power_correct P v ((oddPart p+1)/2)).1]

theorem corrections_length (k : ℕ) : (corrections k).length ≤ k*k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [corrections,List.length_append,List.length_replicate,List.length_cons]
    nlinarith

theorem schedule_length (p : ℕ) [Fact p.Prime] :
    (schedule p).length ≤ ell p ^ 2 + 2 * ell p + 1 := by
  have hp := (Fact.out : p.Prime).one_lt
  let k := depth p
  let m := oddPart p
  have hd : 2^k * m = p/2 := Nat.ordProj_mul_ordCompl_eq_self (p/2) 2
  have he : p ≤ 2 ^ ell p := Nat.le_pow_clog (by decide : 1 < 2) p
  have hm : m < p := by
    have := Nat.le_mul_of_pos_left m (by positivity : 0 < 2^k)
    omega
  have hk : k ≤ ell p := by
    have hpos : 0 < m := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hd; omega)
    have := Nat.le_mul_of_pos_right (2^k) hpos
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  have hc := (corrections_length k).trans (Nat.mul_le_mul hk hk)
  have hlen : (m/2).bits.length ≤ ell p := by
    rw [Nat.size_eq_bits_len,Nat.size_le]
    omega
  have hdig : (digits (m/2)).length = (m/2).bits.length * 2 := by
    simp [digits,List.length_flatMap]
  rw [schedule,List.length_append,List.length_cons,hdig,sq]
  change _ + ((corrections k).length+1) ≤ _
  omega

#print axioms scheduled
#print axioms schedule_length
end CDHDLog.Machine.RootCode
