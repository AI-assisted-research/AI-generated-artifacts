import RunPublic
import Decode

/-! A single schedule from p, advice, g and a nontrivial challenge to the
canonical binary logarithm. Public generator and order data pass around
the implicit-point search and serve again in CRT reconstruction. -/
noncomputable section
namespace CDHDLog.Machine.Public.Explicit
open Bits Bits.Regs CantorCode Polynomial Labels

def runNonzero :=
  (((((runPublic.seq (trialSearch tryPoint)).seq hiddenPoint).seq beforeCRT).seq
    (crtLoop residue)).seq decode)

def nonzeroClock : Polynomial ℕ :=
  publicClock+searchTime+pointClock+1000000*(X+1)^4+crtClock+decodeTime

variable {p : ℕ} [Fact p.Prime] (P : Presentation p) (hp : 2 < p)
    (hP : outerCount p < p) (σ : Word) (hs : σ.length = 4*ell p)
    (J : Jacobian (quintic (parse p σ)))
include hp hP hs in
theorem runNonzero_ok {b : ℝ} (hg : goodCurve b _ J)
    {c : Fin (ell p) → ZMod p} (hc : coordinates J c) (x : ZMod p) (hx : x ≠ 0) :
    ∃ ys, Framed P runNonzero ⟨inputs p σ,[P.g,P.label x],[]⟩
      ⟨words [] [] [] x.val.bits,ys,[]⟩
      (nonzeroClock.eval (ell p)) (queryFactor*ell p^4) := by
  let a := parse p σ
  let := J.law
  obtain ⟨B,hB,h₀⟩ := runPublic_ok P hp σ hs J hg hc
  let u := bank a J B
  have ht := tryPoint_ok P a [] [] hp x J hg u
  obtain ⟨r,hr,hrx,h₁⟩ := trialSearch_success hp hP ht J hg hc hx
  obtain ⟨y,hy,h₂⟩ := hidden_point P a J x r [] hp hg hc hrx u _ (bank_load hp a J B hg)
  let D := affine (quintic a) (r*x) y hy
  have h₃ := before_crt hp a J B hg r
  have hu : load (word r::params a) ≤ 71*(ell p+1)^2 := by
    simpa only [active,List.append_nil,load,add_zero] using active_load a r hp []
  obtain ⟨d,hd,he,h₄⟩ := crt_recovery P a J B D hp hg hB _ _ hu []
  have h₅ := decode_ok hp a J B hg r x y hr hy d hd he
  have first := ((Framed.bit h₀ [P.g,P.label x] []).seq h₁).seq h₂
  have last := ((first.seq (Framed.bit h₃ _ _)).seq h₄).seq (Framed.bit h₅ _ _)
  refine ⟨_,last.mono ?_ ?_⟩
  · simp only [nonzeroClock,eval_add,eval_mul,eval_one,eval_X,eval_ofNat,eval_pow,
      point_clock p,crt_clock hp,le_refl]
  · simpa only [zero_add,add_zero] using queryFactor_bound p

#print axioms runNonzero_ok
end CDHDLog.Machine.Public.Explicit
