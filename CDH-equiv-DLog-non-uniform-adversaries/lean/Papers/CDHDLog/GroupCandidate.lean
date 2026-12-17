import CheckedAnswer

/-! Compile one shifted trial of the supplied common-tape proof. The
shifted second input is reused in the correction c·(y+d). -/
noncomputable section
namespace CDHDLog.Circuits.Compiler
open GroupOps
variable {Ω : Type} {p n l : ℕ} [Fact p.Prime] {A : Bank Ω} {x y : Ω → ZMod p}

namespace GroupOps
variable (G : GroupOps Ω p l n)

def shiftCost (l n : ℕ) := scalarCost l n l + (scalarCost l n l+n)

theorem shift (ha : Wires A G.pub) (hx : Wires A (G.val x)) (r c : ZMod p) :
    Build A (shiftCost l n) (G.val (fun w => r*x w+c)) := by
  apply (G.times ha hx r).bind
  intro B hB hb
  apply (G.literal (ha.weaken hB) c).bind
  intro C hC hc
  exact G.mul C (ha.weaken (hB.trans hC)) _ _ (hb.weaken hC) hc

def correctionCost (l n : ℕ) := scalarCost l n l+(scalarCost l n l+(n+n+(n+n+scalarCost l n l)))

theorem correction {z : Ω → ZMod p} (ha : Wires A G.pub) (hx : Wires A (G.val x))
    (hy : Wires A (G.val y)) (hz : Wires A (G.val z)) (r c d : ZMod p) :
    Build A (correctionCost l n)
      (G.val (fun w => r⁻¹*(z w-r*d*x w-c*y w))) := by
  apply (G.times ha hx (r*d)).bind
  intro B hB hb
  apply (G.times (ha.weaken hB) (hy.weaken hB) c).bind
  intro C hC hc
  have hac := hB.trans hC
  apply (G.subtract (ha.weaken hac) (hz.weaken hac) (hb.weaken hC)).bind
  intro D hD hd
  apply (G.subtract (ha.weaken (hac.trans hD)) hd (hc.weaken hD)).bind
  intro E hE he
  exact G.times (ha.weaken ((hac.trans hD).trans hE)) he r⁻¹

end GroupOps
namespace Reader
variable {G : GroupOps Ω p l n} (R : Reader G)

def trialCost (l n : ℕ) :=
  shiftCost l n+(shiftCost l n+(readCost l n+correctionCost l n))

theorem trial (ha : Wires A G.pub) (hx : Wires A (G.val x)) (hy : Wires A (G.val y))
    (s : Nonuniform.Seed (ZMod p)) :
    Build A (trialCost l n) (G.val (fun w => Nonuniform.candidate (R.answer w) (x w,y w) s)) := by
  let r : ZMod p := s.1
  let c := s.2.1
  let d := s.2.2
  let z := fun w => R.answer w (r*x w+c,y w+d)
  have he : (fun w => Nonuniform.candidate (R.answer w) (x w,y w) s) =
      fun w => r⁻¹*(z w-r*d*x w-c*(y w+d)) := by
    funext w
    change (z w-r*d*x w-c*y w-c*d)/r = _
    rw [div_eq_mul_inv]
    ring
  rw [he]
  apply (G.shift ha hx r c).bind
  intro B hB hb
  apply (G.shift (ha.weaken hB) (hy.weaken hB) 1 d).bind
  intro C hC hc
  simp only [one_mul] at hc
  have hac := hB.trans hC
  apply (R.checked (ha.weaken hac) (hb.weaken hC) hc).bind
  intro D hD hd
  have had := hac.trans hD
  exact G.correction (ha.weaken had) (hx.weaken had) (hc.weaken hD) hd r c d

#print axioms trial
end Reader
end CDHDLog.Circuits.Compiler
