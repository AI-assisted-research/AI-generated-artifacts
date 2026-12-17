import TrialPass

/-! Initialize the nested counters with the public bounds 25ℓ and
1000ℓ² using binary register arithmetic. -/
noncomputable section
namespace CDHDLog.Machine.Public.Explicit
open Bits Bits.Regs

def literalBits : Word → Fragment
  | [] => pass 0
  | b::w => (literalBits w).seq (write 0 b)

theorem literalBits_ok (w : Word) (u : File) :
    BitEffect (literalBits w) (atRest u) (words w [] [] (encode u)) (w.length+2) := by
  induction w with
  | nil => exact pass_ok _ _
  | cons b w ih =>
    have hw := write_ok 0 b (words w [] [] (encode u))
    rw [set0] at hw
    exact (ih.seq hw).mono (by simp)

def literal (n : ℕ) := (literalBits n.bits).seq (push 0 3)

theorem literal_ok (n : ℕ) (u : File) :
    BitEffect (literal n) (atRest u) (atRest (n.bits::u)) (4*n.bits.length+4) :=
  ((literalBits_ok n.bits u).seq (write0 n.bits [] [] u)).mono (by omega)

def initializeTrials :=
  ((((pick 1).seq squareTop).seq (literal 1000)).seq multiply).seq
    ((((pick 2).seq (literal 25)).seq multiply).seq insertZero)

theorem counts_ok (p l A B : ℕ) (v : File) (hp : p.bits.length = l)
    (hA : A.bits.length = 10) (hB : B.bits.length = 5) :
    let r := p.bits::l.bits::v
    BitEffect (((((pick 1).seq squareTop).seq (literal A)).seq multiply).seq
      ((((pick 2).seq (literal B)).seq multiply).seq insertZero))
      (atRest r) (atRest ((B*l).bits::[]::(A*l^2).bits::r)) (300000*(l+1)^2) := by
  let r := p.bits::l.bits::v
  have h₁ := (((pick_ok [p.bits] l.bits v).seq (squareTop_ok l r)).seq
    (literal_ok A _)).seq (multiply_ok A (l^2) r)
  have h₂ := (((pick_ok [(A*l^2).bits,p.bits] l.bits v).seq (literal_ok B _)).seq
    (multiply_ok B l ((A*l^2).bits::r))).seq
    (insert_zero (B*l).bits ((A*l^2).bits::r))
  have ht := h₁.seq h₂
  dsimp only
  refine ht.mono ?_
  have hh := mul_length l l
  rw [← pow_two] at hh
  have hu := mul_length A (l^2)
  have hv := mul_length B l
  have := length_bits l
  simp only [load,hp,hA,hB]
  nlinarith [Nat.pow_le_pow_left (show 10+(l^2).bits.length+1 ≤ 11*(l+1) by omega) 2,
    Nat.pow_le_pow_left (show 5+l.bits.length+1 ≤ 6*(l+1) by omega) 2]

theorem initializeTrials_ok {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (a : Fin 4 → ZMod p) (x : ZMod p) (u : File) :
    BitEffect initializeTrials (atRest (params a ++ u))
      (atRest ((outerCount p).bits::outerWords a x u (outerCount p))) (300000*(ell p+1)^2) := by
  let v := coefficients a ++ [word (twist a),(RootCode.schedule p).reverse] ++ u
  rw [outerWords,best_first,word,ZMod.val_zero]
  exact counts_ok p (ell p) 1000 25 v (order_length hp) (by decide) (by decide)

#print axioms initializeTrials_ok
end CDHDLog.Machine.Public.Explicit
