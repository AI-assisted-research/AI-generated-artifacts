import GroupWires

/-! A bit-controlled scalar multiple by repeated doubling, valid for
both variable circuit outputs and hardwired constants in one order bucket. -/
noncomputable section
namespace CDHDLog.Circuits.Compiler.GroupOps
variable {Ω : Type} {p n l : ℕ} (G : GroupOps Ω p l n) {A : Bank Ω}
    {x : Ω → ZMod p}

def scalarCost (l n k : ℕ) := n+n+k*(n+n+(3+l*12))

theorem scalar_step {z : Ω → ZMod p} {s : Signal Ω} (ha : Wires A G.pub)
    (hx : Wires A (G.val x)) (hz : Wires A (G.val z)) (hs : Can silence A 3 s) :
    Build A (n+n+(3+l*12)) (G.val (fun w => if s w then z w+z w+x w else z w+z w)) := by
  rw [add_assoc n n]
  apply (G.mul A ha z z hz hz).bind
  intro B hB hb
  apply (G.mul B (ha.weaken hB) (fun w => z w+z w) x hb (hx.weaken hB)).bind
  intro C hC hc
  exact G.choose (x:=fun w => z w+z w+x w) (y:=fun w => z w+z w) (s:=s)
    (fun D hD => hs D (hB.trans (hC.trans hD))) hc ((show Wires B (G.val (fun w => z w+z w)) from hb).weaken hC)

theorem scalar (ha : Wires A G.pub) (hx : Wires A (G.val x)) {b : Block Ω} {k : ℕ}
    (hb : BitsCost silence A 3 b) (h : Len b k) :
    Build A (scalarCost l n k) (G.val (fun w => (decode (b w) : ZMod p)*x w)) := by
  induction k generalizing b with
  | zero =>
    have he (w : Ω) : b w = [] := List.length_eq_zero_iff.mp (h w)
    simp only [he,decode,List.foldr_nil,Nat.cast_zero,zero_mul,scalarCost,zero_mul,add_zero]
    exact G.zero ha
  | succ k ih =>
    let t : Block Ω := fun w => (b w).tail
    have hl : Len t k := by intro w; simp [t,h w]
    have ht : BitsCost silence A 3 t := by
      intro i
      have hh : read t i = read b (i+1) := by
        funext w
        simp [read,t,List.getElem?_tail]
      rw [hh]; exact hb _
    have hi := ih ht hl
    have he : (fun w => (decode (b w) : ZMod p)*x w) =
        fun w => let z := (decode (t w) : ZMod p)*x w
                 if read b 0 w then z+z+x w else z+z := by
      funext w
      have hw := h w
      simp only [read,t,decode]
      obtain ⟨c,cs,he⟩ := List.exists_cons_of_ne_nil (show b w ≠ [] by intro h; simp [h] at hw)
      cases c <;> simp [he,Nat.bit] <;> ring
    rw [he,scalarCost,add_mul,one_mul,← add_assoc]
    apply hi.bind
    intro B hB hval
    exact G.scalar_step (s:=read b 0) (ha.weaken hB) (hx.weaken hB) hval
      (fun C hC => hb 0 C (hB.trans hC))

theorem times [Fact p.Prime] (ha : Wires A G.pub) (hx : Wires A (G.val x)) (c : ZMod p) :
    Build A (scalarCost l n l) (G.val (fun w => c*x w)) := by
  let b : Block Ω := fun _ => word l c.val
  have hb : BitsCost silence A 3 b := fun i => constant ((word l c.val)[i]?.getD false)
  have he := G.scalar ha hx hb (k:=l) (fun _ => word_length _ _)
  simpa only [b,decode_word ((ZMod.val_lt c).trans G.fits),ZMod.natCast_zmod_val] using he

theorem literal [Fact p.Prime] (ha : Wires A G.pub) (c : ZMod p) :
    Build A (scalarCost l n l) (G.val (fun _ => c)) := by
  simpa only [mul_one] using G.times (x:=fun _ => 1) ha (G.generator A ha) c

#print axioms scalar
#print axioms times
end CDHDLog.Circuits.Compiler.GroupOps
