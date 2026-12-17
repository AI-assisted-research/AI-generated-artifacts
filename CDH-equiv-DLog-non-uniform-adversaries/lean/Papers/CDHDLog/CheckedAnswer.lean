import GroupScale

/-! A malformed CDH answer is replaced by the encoding of zero. Compare
the validator's full output with [true], including its length. -/
noncomputable section
namespace CDHDLog.Circuits.Compiler
open scoped Classical
variable {Ω : Type} {p n l : ℕ} [Fact p.Prime]

def rescue (e : ZMod p → Bits) (y : Bits) : ZMod p :=
  if h : ∃ z, y = e z then h.choose else 0

theorem rescue_ok {e : ZMod p → Bits} (he : Function.Injective e)
    {y : Bits} {z : ZMod p} (h : y = e z) : rescue e y = z := by
  have hn : ∃ z, y = e z := ⟨z,h⟩
  rw [rescue,dite_eq_left hn]
  exact he (hn.choose_spec.symm.trans h)

theorem run_length (C : Net) (s : Bits) : (C.run s).length = C.outputs.length := by
  simp [Net.run,Net.eval,selectBits]

structure Reader (G : GroupOps Ω p l n) where
  query : Net
  validator : Net
  ordinary : query.ordinary
  validOrd : validator.ordinary
  queryCost : query.cost ≤ n
  validCost : validator.cost ≤ n
  descLength : Len G.pub (3*l)
  correct : ∀ w y, y.length = l →
    (validator.run (G.pub w ++ y) = [true] ↔ ∃ z, y = G.encode w z)

namespace Reader
variable {G : GroupOps Ω p l n} (R : Reader G)

def answer (w : Ω) : Nonuniform.Solver (ZMod p) :=
  fun x => rescue (G.encode w) (R.query.run (G.pub w ++ G.encode w x.1 ++ G.encode w x.2))

theorem validator_length (w : Ω) : R.validator.outputs.length = 1 := by
  have h := (R.correct w _ (G.width w 0)).mpr ⟨0,rfl⟩
  rw [← run_length R.validator (G.pub w ++ G.encode w 0),h]
  rfl

variable {A : Bank Ω} {u : Block Ω} {x y : Ω → ZMod p}

include R in
theorem accept (ha : Wires A G.pub) (hu : Wires A u) (hl : Len u l) :
    Can silence A n (fun w => decide (∃ z, u w = G.encode w z)) := by
  have he : (fun w => decide (∃ z, u w = G.encode w z)) =
      read (fun w => R.validator.run (G.pub w ++ u w)) 0 := by
    funext w
    have hh := R.correct w _ (hl w)
    have hlen := (run_length R.validator (G.pub w ++ u w)).trans (R.validator_length w)
    obtain ⟨a,hs⟩ := List.length_eq_one_iff.mp hlen
    apply Bool.eq_iff_iff.mpr
    simp [read,← hh,hs]
  rw [he]
  exact (invoke _ R.validOrd (ha.join hu R.descLength) (R.descLength.join hl) 0).mono R.validCost

def readCost (l n : ℕ) := n+(n+n)+(n+l*12)

theorem checked (ha : Wires A G.pub) (hx : Wires A (G.val x)) (hy : Wires A (G.val y)) :
    Build A (readCost l n) (G.val (fun w => R.answer w (x w,y w))) := by
  let u := join (join G.pub (G.val x)) (G.val y)
  let r : Block Ω := fun w => R.query.run (u w)
  have he : G.val (fun w => R.answer w (x w,y w)) =
      fun w => if ∃ z, r w = G.encode w z then r w else G.encode w 0 := by
    funext w
    change G.encode w (rescue (G.encode w) (r w)) = _
    by_cases h : ∃ z, r w = G.encode w z
    · simp [rescue,h,h.choose_spec.symm]
    · simp [rescue,h]
  rw [he]
  by_cases hw : R.query.outputs.length = l
  · have hl : Len r l := fun w => (run_length _ _).trans hw
    have hu := (ha.join hx R.descLength).join hy (R.descLength.join (G.len x))
    obtain ⟨B,hB,hb⟩ := run_net A silence R.query R.ordinary hu
      ((R.descLength.join (G.len x)).join (G.len y))
    obtain ⟨C,hC,hc⟩ := G.zero (ha.weaken hB.le)
    have hd : Wires C r := hb.weaken hC.le
    have hv := R.accept (ha.weaken (hB.le.trans hC.le)) hd hl
    have hh := select_block hv hd hc hl (G.len _)
    simp only [decide_eq_true_eq] at hh
    exact Build.then_do ((hB.mono R.queryCost).trans hC) hh
  · have hnot (w : Ω) : ¬∃ z, r w = G.encode w z := by
      rintro ⟨z,hz⟩
      exact hw ((run_length _ _).symm.trans ((congrArg List.length hz).trans (G.width _ _)))
    simp only [hnot,ite_false]
    exact (G.zero ha).mono (by unfold readCost; omega)

#print axioms checked
end Reader
end CDHDLog.Circuits.Compiler
