import PickOrder

/-! A logarithm of the first input gives a scalar for the second input.
A wrong-length answer cannot witness logCorrect, so the scalar in that
case can be any existing block of the required width. -/
noncomputable section
namespace CDHDLog.Circuits.Compiler
open scoped Classical
variable {L : Level} {n p : ℕ}

def scalingCost (l n : ℕ) := 3+3*(n+GroupOps.scalarCost l n l+l)

theorem Components.scale_log [Fact p.Prime] (C : Components L n)
    (S : Net) (hs : S.ordinary) (ht : S.cost ≤ n) (hp : p < 2 ^ L.width) :
    ∃ E : Net, E.ordinary ∧ E.cost ≤ scalingCost L.width n ∧ E.outputs.length = L.width ∧
      ∀ a : Desc L p, ∀ x y : ZMod p,
      S.run (L.desc a.val ++ label a.val a.property x) = word L.width x.val →
      E.run (L.desc a.val ++ label a.val a.property x ++ label a.val a.property y) =
        label a.val a.property (x*y) := by
  let d := fun w : Scene L p => w.1.val
  let h := fun w : Scene L p => w.1.property
  let x := fun w : Scene L p => w.2.1
  let y := fun w : Scene L p => w.2.2
  let G := C.system d h hp
  have hd : Len G.pub (3*L.width) := fun _ => desc_length _ _
  have hx := hd.join (G.len x)
  have hi := hx.join (G.len y)
  obtain ⟨hu,hy⟩ := (source_wires hi).split hx
  have ha := (hu.split hd).1
  obtain ⟨B,hB,hb⟩ := run_net _ silence S hs hu hx
  let z := fun w => S.run (G.pub w ++ G.val x w)
  let b := if S.outputs.length = L.width then z else G.val y
  have hw : Wires B b := by
    unfold b
    split
    · exact hb
    · exact hy.weaken hB.le
  have hl : Len b L.width := by
    unfold b
    split
    · rename_i he
      exact fun _ => (run_length _ _).trans he
    · exact G.len _
  obtain ⟨D,hD,hh⟩ := G.scalar (ha.weaken hB.le) (hy.weaken hB.le) hw.ready hl
  obtain ⟨E,hE,hc,hlen,he⟩ := finish hi (G.len _) ((hB.mono ht).trans hD) hh
  refine ⟨E,hE,hc,hlen,?_⟩
  intro a u v hgood
  have hslen : S.outputs.length = L.width :=
    (run_length _ _).symm.trans ((congrArg List.length hgood).trans (word_length _ _))
  have hz : b (a,u,v) = word L.width u.val := by rw [show b = z by simp [b,hslen]]; exact hgood
  have hv := he (a,u,v)
  change E.run _ = label a.val a.property ((decode (b (a,u,v)) : ZMod p)*v) at hv
  rw [hz,decode_word ((ZMod.val_lt u).trans hp),ZMod.natCast_zmod_val] at hv
  exact hv

def reverseCost (l n r : ℕ) := selectCost l (scalingCost l n) r

theorem Components.reverse_log (C : Components L n)
    (S : Net) (hs : S.ordinary) (ht : S.cost ≤ n) :
    ∃ D : Net, D.ordinary ∧ D.cost ≤ reverseCost L.width n (Finset.univ.image L.p).card ∧
      ∀ d, logSuccess L d S ≤ cdhSuccess L d D := by
  let g := fun w : Pairs L => logCorrect L w.1 S w.2.1
  have hh (o : L.Orders) : ∃ E : Net, E.ordinary ∧ E.cost ≤ scalingCost L.width n ∧
      E.outputs.length = L.width ∧
      ∀ w : Pairs L, index L w.1 = o → g w → E.run (arguments w) = product w := by
    let : Fact o.val.Prime := ⟨(L.order_properties o).1⟩
    obtain ⟨E,hE,hc,hl,he⟩ := C.scale_log S hs ht (L.order_properties o).2
    refine ⟨E,hE,hc,hl,?_⟩
    rintro ⟨d,x,y⟩ rfl hg
    have hu : S.run (L.desc d ++ label d rfl x) = word L.width x.val := by
      rw [label_refl]
      exact hg
    have e : E.run (L.desc d ++ label d rfl x ++ label d rfl y) = label d rfl (x*y) :=
      he ⟨d,rfl⟩ x y hu
    simpa only [label_refl,arguments,product] using e
  obtain ⟨D,hD,hc,he⟩ := merge g hh
  refine ⟨D,hD,hc,?_⟩
  intro d
  let : Fact (L.p d).Prime := ⟨L.prime d⟩
  apply Nonuniform.mean_mono
  intro x
  rw [← Nonuniform.mean_const (X:=ZMod (L.p d)) (if logCorrect L d S x then 1 else 0)]
  apply Nonuniform.mean_mono
  intro y
  split_ifs with h h' <;> norm_num
  exact h' (he ⟨d,x,y⟩ h)

#print axioms Components.reverse_log
end CDHDLog.Circuits.Compiler
