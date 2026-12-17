import ScanStep
import ClearProjection

/-!
CDH–DLog, PDF 0e046522145e4746b2fe023b07b4c37e13ad950a3449f853747ded466f7ea07d,
§5.2. Scan all q public residues, including zero, by a countdown. The
hidden target is held fixed and the whole scan uses zero additional CDH.
-/
noncomputable section
namespace CDHDLog.Machine.Public.Explicit
open Bits Bits.Regs CantorCode Hidden
open scoped Classical

def answer (q d i : ℕ) := if i ≤ d%q then d%q else 0

theorem answer_step {G : Type} [AddCommGroup G] {B D : G} {q d i N : ℕ}
    (ho : addOrderOf B = N) (hn : N ≠ 0) (hd : d • B = D)
    (hq : q ∣ N) (hi : i < q) :
    (if (N/q*i) • B = (N/q) • D then i else answer q d (i+1)) = answer q d i := by
  subst D
  have he : (N/q*i) • B = (N/q) • (d • B) ↔ i = d%q := by
    have hh := projection_order B (ho.trans_ne hn) (q := q) (by rwa [ho])
    rw [ho] at hh
    rw [mul_comm,mul_smul,smul_comm (N/q) d,nsmul_inj_mod,hh,Nat.mod_eq_of_lt hi]
  unfold answer
  simp only [he]
  split_ifs <;> omega

def scanTime (p : ℕ) := ell p^4*(2+scanStepCost*(limit p)^2+70*(ell p^4))+3

variable {p : ℕ} [Fact p.Prime] (P : Presentation p)
    (a : Fin 4 → ZMod p) (J : Jacobian (quintic a)) (B D : Reduced (quintic a))

theorem scan_loop (hp : 2 < p) (q z L N d : ℕ)
    (hq : q ∣ N) (hc : q ≤ ell p ^ 4) (hz : z < L) (hl : L ≤ N)
    (hn : N.bits.length ≤ limit p) (r : File) (ys : List P.G) :
    let := J.law
    addOrderOf B = N → d • B = D →
    let k := N/q
    let u := frame (pack a B 0) ++ r
    let hs := handles P (pack a D (k • D))
    Framed P (countdown scanStep) ⟨atRest (live q 0 k z L N ++ u),hs,ys⟩
      ⟨atRest ((d%q).bits::k.bits::z.bits::L.bits::N.bits::u),hs,ys⟩ (scanTime p) 0 := by
  let := J.law
  dsimp only
  intro ho hd
  let k := N/q
  let u := frame (pack a B 0) ++ r
  let hs := handles P (pack a D (k • D))
  let R := fun i => (answer q d i).bits::k.bits::z.bits::L.bits::N.bits::u
  have hN : 0 < N := by omega
  have hq' := Nat.pos_of_dvd_of_pos hq hN
  have hk := (bits_mono (Nat.div_le_self N q)).trans hn
  have hZ := (bits_mono (hz.le.trans hl)).trans hn
  have hL := (bits_mono hl).trans hn
  have hc' : q < limit p := hc.trans_lt (cutoff p)
  have he := Framed.countdown_ok (P := P) R hs ys q (scanStepCost*(limit p)^2)
    (fun _ => 0) (body := scanStep) (by
      intro i hi
      have ht : (answer q d (i+1)).bits.length ≤ limit p := by
        apply (length_bits _).trans
        unfold answer
        have := Nat.mod_lt d hq'
        split <;> omega
      have hh := scanStep_ok i (answer q d (i+1)) k z L N P a J B D hp (by omega)
        ht hk hZ hL hn r ys
      dsimp only [k] at hh
      rw [answer_step ho hN.ne' hd hq hi] at hh
      exact hh)
  have hstart : answer q d q = 0 := by simp [answer,Nat.mod_lt d hq']
  have hend : answer q d 0 = d%q := by simp [answer]
  simp only [R,hstart,hend,Finset.sum_const_zero] at he
  apply he.mono _ le_rfl
  exact Nat.add_le_add_right (Nat.mul_le_mul hc
    (Nat.add_le_add_left (Nat.mul_le_mul_left 70 hc) _)) _

#print axioms scan_loop
end CDHDLog.Machine.Public.Explicit
