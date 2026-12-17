import WireFamily
import GroupWires

/-! A single-query variant of the reverse circuit. Exponentiation
works across different orders and with noncanonical representations.
The loop follows the scalar recurrence used in GroupScale.lean. -/
noncomputable section
namespace CDHDLog.Circuits.Compiler.Power
open Machine
open scoped Classical
abbrev Inputs (L : Level) := Request L .reverse
abbrev Val (L : Level) := (r : Inputs L) → ZMod (L.p r.d)
def Good {L : Level} (x : Val L) (u : Block (Inputs L)) :=
  ∀ r, L.repr r.d (x r) (u r)

variable {L : Level} {A : Bank (Inputs L)} {op : Ops}
    {x y : Val L} {u v : Block (Inputs L)}

theorem Good.len (h : Good x u) : Len u L.width := fun r => L.length _ _ _ (h r)

theorem add (ho : Correct L op) (hd : Wires A Request.desc)
    (hu : Wires A u) (hv : Wires A v) (hx : Good x u) (hy : Good y v) :
    ∃ B z, Extend silence A B op.cost ∧ Wires B z ∧ Good (fun r => x r + y r) z := by
  obtain ⟨B,hB,e⟩ := run_net A silence _ ho.mul
    ((hd.join hu Request.descLen).join hv (Request.descLen.join hx.len))
    ((Request.descLen.join hx.len).join hy.len)
  exact ⟨B,_,hB.mono (by unfold Ops.cost; omega),e,fun r =>
    (ho.ok _ _ _ _ _ (hx r) (hy r)).1⟩

theorem zero (ho : Correct L op) (hd : Wires A Request.desc)
    (hu : Wires A u) (hx : Good x u) :
    ∃ B z, Extend silence A B (op.cost+op.cost) ∧ Wires B z ∧ Good (fun _ => 0) z := by
  obtain ⟨B,hB,e⟩ := run_net A silence _ ho.neg (hd.join hu Request.descLen)
    (Request.descLen.join hx.len)
  have hg : Good (fun r => -x r) (fun r => op.neg.run (r.desc ++ u r)) :=
    fun r => (ho.ok _ _ _ _ _ (hx r) (hx r)).2.1
  obtain ⟨C,z,hC,hz,hg'⟩ := add ho (hd.weaken hB.le) e (hu.weaken hB.le) hg hx
  exact ⟨C,z,((hB.mono (m:=op.cost) (by unfold Ops.cost; omega)).trans hC),hz,
    by simpa only [neg_add_cancel] using hg'⟩

def budget (c w k : ℕ) := c+c+k*(c+c+w*12)

theorem scalar (ho : Correct L op) (hd : Wires A Request.desc)
    (hu : Wires A u) (hx : Good x u) {b : Block (Inputs L)} {k : ℕ}
    (hb : Wires A b) (hl : Len b k) :
    ∃ B z, Extend silence A B (budget op.cost L.width k) ∧ Wires B z ∧
      Good (fun r => (decode (b r) : ZMod (L.p r.d))*x r) z := by
  induction k generalizing b with
  | zero =>
    have he (r : Inputs L) : b r = [] := List.length_eq_zero_iff.mp (hl r)
    simp only [he,decode,List.foldr_nil,Nat.cast_zero,zero_mul,budget,add_zero]
    exact zero ho hd hu hx
  | succ k ih =>
    let t := fun r => (b r).tail
    have ht : Wires A t := by
      intro i
      have hh : read t i = read b (i+1) := by
        funext r
        simp [read,t,List.getElem?_tail]
      rw [hh]; exact hb _
    have hl' : Len t k := by intro r; simp [t,hl r]
    obtain ⟨B,z,hB,hz,hg⟩ := ih ht hl'
    obtain ⟨C,d,hC,hd',hdg⟩ := add ho (hd.weaken hB.le) hz hz hg hg
    obtain ⟨E,v,hE,hv,hvg⟩ := add ho (hd.weaken (hB.trans hC).le) hd'
      (hu.weaken (hB.trans hC).le) hdg hx
    have hs := (hB.trans (hC.trans hE)).le _ (hb 0)
    obtain ⟨F,hF,hf⟩ := select_block (t:=0) (Bank.ready hs) hv (hd'.weaken hE.le) hvg.len hdg.len
    refine ⟨F,_,(((hB.trans hC).trans hE).trans hF).mono ?_,hf,?_⟩
    · simp only [budget,Nat.succ_mul]; omega
    intro r
    let a : ZMod (L.p r.d) := (decode (t r) : ZMod (L.p r.d))*x r
    have he : (decode (b r) : ZMod (L.p r.d))*x r =
        if read b 0 r then a+a+x r else a+a := by
      obtain ⟨i,is,ei⟩ := List.exists_cons_of_ne_nil (show b r ≠ [] by intro e; have hh := hl r; simp [e] at hh)
      cases i <;> simp [ei,a,t,decode,read,Nat.bit] <;> ring
    dsimp only
    rw [he]
    split <;> first | exact hvg r | exact hdg r

#print axioms scalar
end CDHDLog.Circuits.Compiler.Power
