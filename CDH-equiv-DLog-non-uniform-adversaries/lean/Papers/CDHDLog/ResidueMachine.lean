import ScanLayout
import CRTLoop

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5.2. A complete prime-order discrete logarithm scan on a hidden divisor.
The sole querying stage is projection, performed once before the q tests.
The public and hidden frames are restored for the next prime.
-/
noncomputable section
namespace CDHDLog.Machine.Public.Explicit
open Bits Bits.Regs CantorCode Hidden

def residue := (((enterScan.seq projection).seq (countdown scanStep)).seq resetFrame).seq forgetK

def residueTime (p R : ℕ) :=
  7400*(limit p)^2 + ((2*ell p+1)*(digitBound*ell p+7) + 8*limit p +
    4*(242*limit p+R)+12) + scanTime p + 2756 + 600*limit p

def residueCalls (p : ℕ) := (2*ell p+1)*(digitBound*ell p)

variable {p : ℕ} [Fact p.Prime] (P : Presentation p)
    (a : Fin 4 → ZMod p) (J : Jacobian (quintic a)) (B D : Reduced (quintic a))

theorem residue_ok (hp : 2 < p) (q z L N d R : ℕ)
    (hq : q ∣ N) (hc : q ≤ ell p ^ 4) (hz : z < L) (hl : L ≤ N)
    (hn : N.bits.length ≤ limit p) (hN : N.bits.length ≤ 2*ell p+1)
    (r : File) (hr : load r ≤ R) (ys : List P.G) :
    let := J.law
    addOrderOf B = N → d • B = D →
    let u := frame (pack a B 0) ++ r
    let hs := handles P (pack a D 0)
    Framed P residue ⟨atRest (arguments q z L N ++ u),hs,ys⟩
      ⟨atRest ((d%q).bits::(arguments q z L N ++ u)),hs,ys⟩
      (residueTime p R) (residueCalls p) := by
  let := J.law
  dsimp only
  intro ho hd
  let K := limit p
  let k := N/q
  let b := frame (pack a B 0)
  let v := live q 0 k z L N ++ (b++q.bits::r)
  let hs := handles P (pack a D 0)
  have hK := (weight_pos p).trans (large p)
  have hq' := Nat.pos_of_dvd_of_pos hq (show 0 < N by omega)
  have hi : q < K := hc.trans_lt (cutoff p)
  have hQ : q.bits.length ≤ K := (length_bits q).trans hi.le
  have hk : k.bits.length ≤ K := (bits_mono (Nat.div_le_self N q)).trans hn
  have hZ := (bits_mono (hz.le.trans hl)).trans hn
  have hL := (bits_mono hl).trans hn
  have hb : load b ≤ 165*K :=
    (frame_load (pack a B 0)).trans (Nat.mul_le_mul_left _ (large p))
  have hd' := (bits_mono (Nat.mod_lt d hq').le).trans hQ
  have h₁ := enterScan_ok q z L N (pack a B 0) hQ hZ hL hn hq' r
  have h₂ := projection_ok P a J D hp k v ys
  have h₃ := scan_loop P a J B D hp q z L N d hq hc hz hl hn (q.bits::r) ys ho hd
  have h₄ := Hidden.reset_ok P a J D (k • D) ((d%q).bits::k.bits::z.bits::L.bits::N.bits::(b++q.bits::r)) ys
  have h₅ := forgetK_ok q z L N k (d%q) hk hd' hQ b r (frame_size _) hb hZ hL hn hK
  have he := ((((Framed.bit h₁ hs ys).seq h₂).seq h₃).seq h₄).seq (Framed.bit h₅ _ _)
  have hv : load v ≤ 242*limit p+R := by
    simp only [v,load_append,live,load,show (0:ℕ).bits.length = 0 by rfl]
    unfold K at *
    omega
  have hk' : k.bits.length ≤ 2*ell p+1 := (bits_mono (Nat.div_le_self N q)).trans hN
  have hp' := (bits_mono (Nat.sub_le p 2)).trans ((weight_length p).trans (large p))
  apply he.mono
  · have := Nat.mul_le_mul_right (digitBound*ell p+7) hk'
    unfold residueTime time
    omega
  · simpa only [zero_add,add_zero,residueCalls] using Nat.mul_le_mul_right (digitBound*ell p) hk'

theorem residue_scan (hp : 2 < p) {β : ℝ} (hg : goodCurve β _ J)
    (hB : generates J B) (d R : ℕ) (r : File) (hr : load r ≤ R) (ys : List P.G) :
    let := J.law
    d • B = D → ResidueScan P residue (cardJ J) d
      (frame (pack a B 0) ++ r) (handles P (pack a D 0)) ys
      (residueTime p R) (residueCalls p) := by
  let := J.law
  let := J.finite
  have ho : addOrderOf B = cardJ J := by
    have hz : ∀ a, a ∈ AddSubgroup.zmultiples B := by
      intro a
      obtain ⟨d,rfl⟩ := hB a
      exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples B) d
    rw [addOrderOf_eq_card_of_forall_mem_zmultiples hz,Nat.card_eq_fintype_card]
    rfl
  have hN : (cardJ J).bits.length ≤ 2*ell p+1 := by
    rw [Nat.size_eq_bits_len,Nat.size_le]
    exact order_bound J hg
  have hn := remaining_length _ (prime_cover J hg) 0
  rw [remaining_end _ (prime_cover J hg),Nat.prod_primeFactors_of_squarefree hg.2.2.2.2.1] at hn
  dsimp only
  intro hd q hq z L hz hl
  have hc := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp (prime_cover J hg hq)).1)
  exact residue_ok P a J B D hp q z L (cardJ J) d R (Nat.mem_primeFactors.mp hq).2.1
    hc hz hl hn hN r hr ys ho hd

theorem crt_recovery (hp : 2 < p) {β : ℝ} (hg : goodCurve β _ J)
    (hB : generates J B) (R : ℕ) (r : File) (hr : load r ≤ R) (ys : List P.G) :
    let := J.law
    let N := cardJ J
    let u := frame (pack a B 0) ++ r
    let hs := handles P (pack a D 0)
    ∃ d : ℕ, d < N ∧ d • B = D ∧ Framed P (crtLoop residue)
      ⟨atRest ((ell p ^ 4).bits::N.bits::u),hs,ys⟩
      ⟨atRest (d.bits::N.bits::N.bits::u),hs,ys⟩
      (crtTime p (residueTime p R)) ((2*ell p+1)*residueCalls p) := by
  let := J.law
  let := J.finite
  obtain ⟨d,hd⟩ := hB D
  have he := crt_loop J hg (residue_scan P a J B D hp hg hB d R r hr ys hd)
  have heq : (d%cardJ J) • B = D := by
    have hc : cardJ J • B = 0 := card_nsmul_eq_zero
    conv_rhs => rw [← hd,← Nat.mod_add_div d (cardJ J),add_smul,mul_comm (cardJ J),
      mul_smul,hc,smul_zero,add_zero]
  exact ⟨d%cardJ J,Nat.mod_lt _ (Nat.pos_of_ne_zero hg.2.2.2.2.1.ne_zero),heq,he⟩

#print axioms residue_scan
#print axioms crt_recovery
end CDHDLog.Machine.Public.Explicit
